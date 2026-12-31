use super::{
    Failure, FrameError, FrameHeader, NextStep, StepFrame, Stepper, TypedFrame, randomized_hash,
};
use crate::flow_control::RoutingPolicy;
use crate::generics::FrameSink;
use crate::impls::{FrameFactory, FrameManager, Recycler};
use crate::ingest::OutcomeSlot;
use crate::utils::random;
use euhedral_hardware_utils::affinity;
use euhedral_hardware_utils::topology::CpuInfo;
use std::convert::Infallible;
use std::fmt;
use std::marker::PhantomData;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// Keeps a value when true.
type Filter<T> = Arc<dyn Fn(&T) -> bool + Send + Sync>;

mod payload;
mod report;
mod routing;
mod transition;

use payload::{filter_input, passed_previous, transform};
use report::report;
use routing::{StagePlacement, next_seed, placement, rewind, stage_placement, stage_seed};
use transition::{Transition, clear_disposition, transition};

/// Reads the topology record of the calling thread's CPU; tests inject a fixed one.
/// Function returning the current logical CPU's topology info, injectable for custom pipeline composition.
pub type CpuReader = fn() -> Option<CpuInfo>;

/// The reader a pipeline uses outside tests.
fn system_cpu() -> Option<CpuInfo> {
    affinity::current_cpu_info().copied()
}

/// The seed an unordered first stage is randomized with until its factory gives it its own.
const ROOT_SEED: u64 = 17;

/// How a chain ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Status {
    Success,
    Filtered,
    Cancelled,
    Failed,
}

/// How a chain ended, with the failure if it failed.
#[derive(Debug)]
pub enum Outcome {
    /// The terminal consumer took the output.
    Success,
    /// A filter rejected the value; later stages never ran.
    Filtered,
    /// The chain was killed or a stage cancelled it.
    Cancelled,
    /// A stage failed, or the next stage could not be scheduled.
    Failed(Failure),
}

impl Outcome {
    pub fn status(&self) -> Status {
        match self {
            Self::Success => Status::Success,
            Self::Filtered => Status::Filtered,
            Self::Cancelled => Status::Cancelled,
            Self::Failed(_) => Status::Failed,
        }
    }

    pub fn failure(&self) -> Option<&(dyn std::error::Error + Send + Sync + 'static)> {
        match self {
            Self::Failed(failure) => Some(&**failure),
            _ => None,
        }
    }
}

/// The stages of a pipeline and the value each one made, held inline in every chain: `Input` is
/// what the pipeline takes and `Output` what its last stage makes.
///
/// [`PipelineBuilder`] makes every chain; the trait is sealed. A chain moves between threads with
/// its frame and is used by one thread at a time.
pub trait Chain: sealed::Steps {}

impl<T: sealed::Steps> Chain for T {}

mod sealed {
    use super::{FrameError, RoutingPolicy};

    /// What a chain does; `Option<I>` is the chain of no stages, holding the input.
    pub trait Steps: Send + 'static {
        type Input: Send + 'static;
        type Output: Send + 'static;
        /// The number of stages.
        const STAGES: usize;

        /// A chain with the same stages and no values.
        fn empty(&self) -> Self;

        fn fill(&mut self, input: Self::Input);

        /// The value of the last stage, if the chain holds it.
        fn output(&self) -> Option<&Self::Output>;

        fn take_output(&mut self) -> Option<Self::Output>;

        /// Runs `stage`, which is below [`STAGES`](Self::STAGES): `Ok(false)` if a filter dropped the
        /// value it made.
        fn run(&mut self, stage: usize) -> Result<bool, FrameError>;

        /// Whether `stage` is ordered, and the routing policy it was given.
        fn route(&self, stage: usize) -> (bool, Option<RoutingPolicy>);

        /// Drops every value.
        fn clear(&mut self);
    }
}

use sealed::Steps;

impl<I: Send + 'static> Steps for Option<I> {
    type Input = I;
    type Output = I;
    const STAGES: usize = 0;

    fn empty(&self) -> Self {
        None
    }

    fn fill(&mut self, input: I) {
        *self = Some(input);
    }

    fn output(&self) -> Option<&I> {
        self.as_ref()
    }

    fn take_output(&mut self) -> Option<I> {
        self.take()
    }

    fn run(&mut self, _stage: usize) -> Result<bool, FrameError> {
        Err(FrameError::failed("a pipeline input has no stage to run"))
    }

    fn route(&self, _stage: usize) -> (bool, Option<RoutingPolicy>) {
        (false, None)
    }

    fn clear(&mut self) {
        *self = None;
    }
}

/// One stage of a [`Chain`]: the chain before it, the function it runs, and the value it made.
pub struct ChainStep<Prev: Chain, F, Out> {
    prev: Prev,
    function: Arc<F>,
    /// Drops the input of this stage.
    filter: Option<Filter<Prev::Output>>,
    ordered: bool,
    policy: Option<RoutingPolicy>,
    value: Option<Out>,
}

impl<Prev: Chain, F, Out> ChainStep<Prev, F, Out> {
    /// Whether the input passes the filter. A missing input passes, so the stage reports it.
    fn passes(&self) -> bool {
        filter_input(self.prev.output(), self.filter.as_deref())
    }
}

impl<Prev, F, Out> Steps for ChainStep<Prev, F, Out>
where
    Prev: Chain,
    F: Fn(Prev::Output) -> Result<Out, FrameError> + Send + Sync + 'static,
    Out: Send + 'static,
{
    type Input = Prev::Input;
    type Output = Out;
    const STAGES: usize = Prev::STAGES + 1;

    fn empty(&self) -> Self {
        Self {
            prev: self.prev.empty(),
            function: Arc::clone(&self.function),
            filter: self.filter.clone(),
            ordered: self.ordered,
            policy: self.policy,
            value: None,
        }
    }

    fn fill(&mut self, input: Self::Input) {
        self.prev.fill(input);
    }

    fn output(&self) -> Option<&Out> {
        self.value.as_ref()
    }

    fn take_output(&mut self) -> Option<Out> {
        self.value.take()
    }

    fn run(&mut self, stage: usize) -> Result<bool, FrameError> {
        let index = Prev::STAGES;
        if stage < index {
            // The stage that made this stage's input filters it, so a dropped value goes no further.
            return passed_previous(self.prev.run(stage), stage, index, || self.passes());
        }
        if index == 0 && !self.passes() {
            return Ok(false);
        }
        transform(
            self.prev.take_output(),
            &mut self.value,
            |input| (self.function)(input),
            || FrameError::failed("pipeline stage ran without its input"),
        )
    }

    fn route(&self, stage: usize) -> (bool, Option<RoutingPolicy>) {
        if stage < Prev::STAGES {
            self.prev.route(stage)
        } else {
            (self.ordered, self.policy)
        }
    }

    fn clear(&mut self) {
        self.prev.clear();
        self.value = None;
    }
}

/// One run of a typed, multi-stage pipeline whose stages are scheduled one after another.
///
/// Build a pipeline with [`builder`](Self::builder), add stages with
/// [`fan_out`](PipelineBuilder::fan_out) or [`fan_in`](PipelineBuilder::fan_in), and bind it to a
/// sink and a final consumer with [`compose_fanned_out`](PipelineBuilder::compose_fanned_out) or
/// [`compose_fanned_in`](PipelineBuilder::compose_fanned_in). That returns a [`FrameManager`] that
/// hands out chains: [`get_or_create`](FrameManager::get_or_create) takes the input, and the chain is
/// then dispatched like any other frame. `C` is the chain of stages the builder made.
///
/// A chain is one frame that steps through its stages, offering itself to the sink after each. A
/// fan-in stage stays ordered with the other chains of its pipeline; a fan-out stage may run in
/// parallel with them.
///
/// When the chain ends (consumed, filtered, cancelled or failed) it clears its payload and returns
/// to its pool, then reports its [`Outcome`].
///
/// ```
/// use euhedral_core::frames::{FrameBox, PipelineFrame};
/// use euhedral_core::generics::{AbstractExecutor, FrameSink};
/// use euhedral_core::impls::DefaultExecutor;
/// use std::collections::VecDeque;
/// use std::sync::atomic::AtomicBool;
/// use std::sync::{Arc, Mutex};
///
/// #[derive(Default)]
/// struct Queue(Mutex<VecDeque<FrameBox>>);
///
/// impl FrameSink for Queue {
///     fn offer(&self, frame: FrameBox) -> Result<(), FrameBox> {
///         self.0.lock().unwrap().push_back(frame);
///         Ok(())
///     }
/// }
///
/// let sink = Arc::new(Queue::default());
/// let output = Arc::new(Mutex::new(Vec::new()));
/// let consumer_output = output.clone();
/// let mut chains = PipelineFrame::<u32>::builder()
///     .fan_out(|value| value * 2)
///     .fan_in(|value| format!("result={value}"))
///     .compose_fanned_out(sink.clone(), move |text| consumer_output.lock().unwrap().push(text),
///         Arc::new(AtomicBool::new(false)));
///
/// let executor = DefaultExecutor::new();
/// let mut frame: FrameBox = chains.get_or_create(21).into_box();
/// loop {
///     executor.run(frame);
///     let Some(next) = sink.0.lock().unwrap().pop_front() else { break };
///     frame = next;
/// }
/// assert_eq!(*output.lock().unwrap(), ["result=42"]);
/// ```
pub type PipelineFrame<I, C = Option<I>> = StepFrame<PipelineStepper<I, C>>;

/// The stage state machine of a [`PipelineFrame`].
pub struct PipelineStepper<I, C> {
    chain: C,
    sink: Arc<dyn FrameSink>,
    /// The seed of the routing hashes of the stages after the first: stage `n` takes `routing_seed + n - 1`.
    routing_seed: u64,
    /// The first stage's routing hash, saved while the chain is on a later stage.
    first_hash: u64,
    stage: usize,
    cpu: CpuReader,
    filtered: bool,
    cancelled: bool,
    /// Where this run's outcome goes, and what runs after it is there.
    outcome: Option<Arc<OutcomeSlot>>,
    completion: Option<Arc<dyn Fn() + Send + Sync>>,
    input: PhantomData<fn(I)>,
}

impl<I: Send + 'static> PipelineFrame<I> {
    /// Starts a pipeline definition taking `I`.
    pub fn builder() -> PipelineBuilder<Option<I>> {
        PipelineBuilder {
            chain: None,
            filter: None,
        }
    }
}

impl<I: Send + 'static, C: Chain<Input = I>> PipelineFrame<I, C> {
    #[allow(clippy::too_many_arguments)]
    fn chain(
        id_hash: u64,
        input: I,
        chain: C,
        sink: Arc<dyn FrameSink>,
        recycler: Recycler<Self>,
        kill_switch: Arc<AtomicBool>,
        routing_seed: u64,
        cpu: CpuReader,
    ) -> TypedFrame<Self> {
        let mut header = FrameHeader::with_kill_switch(id_hash, Some(kill_switch));
        let (ordered, policy) = chain.route(0);
        if !ordered {
            header.randomize_hash(ROOT_SEED);
        }
        if let Some(policy) = policy {
            header.set_routing_policy(policy);
        }
        let mut stepper = PipelineStepper {
            chain,
            sink,
            routing_seed,
            first_hash: id_hash,
            stage: 0,
            cpu,
            filtered: false,
            cancelled: false,
            outcome: None,
            completion: None,
            input: PhantomData,
        };
        stepper.chain.fill(input);
        StepFrame::new(header, stepper, recycler)
    }

    /// The index of the stage the chain runs next; the last stage is the consumer.
    pub fn stage(&self) -> usize {
        self.stepper.stage
    }

    /// The number of scheduled stages, the consumer included.
    pub fn stage_count(&self) -> usize {
        C::STAGES
    }

    /// Publishes this run's outcome to `outcome`, if any, and then runs `completion`. A run dropped
    /// or recycled before it ends publishes [`Outcome::Cancelled`] and runs `completion`.
    pub(crate) fn report_to(
        &mut self,
        outcome: Option<Arc<OutcomeSlot>>,
        completion: Arc<dyn Fn() + Send + Sync>,
    ) {
        self.stepper.outcome = outcome;
        self.stepper.completion = Some(completion);
    }
}

impl<I, C: Chain<Input = I>> PipelineStepper<I, C> {
    fn refill(&mut self, input: I, routing_seed: u64) {
        self.chain.fill(input);
        self.routing_seed = routing_seed;
    }

    /// The routing hash of `stage`, which is after the first: the chain's id hash if the stage is
    /// ordered, else the id hash randomized with the stage's seed.
    fn routing_hash_of(&self, stage: usize, id_hash: u64) -> u64 {
        if self.chain.route(stage).0 {
            id_hash
        } else {
            randomized_hash(id_hash, stage_seed(self.routing_seed, stage as u64))
        }
    }
}

impl<I, C> PipelineStepper<I, C> {
    /// Ends a run that will not report its outcome as cancelled, then notifies its completion.
    fn abandon(&mut self) {
        let outcome = self.outcome.take();
        let completion = self.completion.take();
        Self::report_terminal(Outcome::Cancelled, outcome, completion);
    }

    fn report_terminal(
        outcome: Outcome,
        slot: Option<Arc<OutcomeSlot>>,
        completion: Option<Arc<dyn Fn() + Send + Sync>>,
    ) {
        report(
            outcome,
            slot,
            completion,
            |slot, outcome, completion| {
                slot.finish(outcome);
                completion
            },
            |completion| completion(),
        );
    }
}

impl<I: Send + 'static, C: Chain<Input = I>> Stepper for PipelineStepper<I, C> {
    type Terminal = Outcome;
    type Parker = Infallible;
    type AfterRecycle = (
        Outcome,
        Option<Arc<OutcomeSlot>>,
        Option<Arc<dyn Fn() + Send + Sync>>,
    );

    /// Runs the current stage: transforms the value and filters it, or, on the last stage, hands it
    /// to the consumer.
    fn execute_step(&mut self) -> Result<(), FrameError> {
        let passed = self
            .chain
            .run(self.stage)
            .inspect_err(|error| self.cancelled = error.is_cancelled())?;
        self.filtered = !passed;
        Ok(())
    }

    /// Ends the chain if it was cancelled, filtered or consumed; otherwise moves to the next stage,
    /// stamping its routing policy, or the default after a routed stage, with this CPU as the
    /// origin.
    fn next_step(&mut self, header: &FrameHeader) -> NextStep<Self> {
        match transition(self.stage, C::STAGES, self.cancelled, self.filtered) {
            Transition::Cancelled => NextStep::Finish(Outcome::Cancelled),
            Transition::Filtered => NextStep::Finish(Outcome::Filtered),
            Transition::Success => NextStep::Finish(Outcome::Success),
            Transition::Advance(next) => {
                if self.stage == 0 {
                    self.first_hash = header.routing_hash();
                }
                self.stage = next;
                // A routed stage's policy ends with it, so an ordered stage after it keeps its order.
                let policy = placement(
                    self.chain.route(self.stage).1,
                    || self.chain.route(self.stage - 1).1,
                    RoutingPolicy::default,
                );
                NextStep::Advance {
                    routing_hash: self.routing_hash_of(self.stage, header.id_hash()),
                    placement: policy.map(|policy| (policy, (self.cpu)())),
                }
            }
        }
    }

    fn sink(&self) -> Arc<dyn FrameSink> {
        Arc::clone(&self.sink)
    }

    fn park(_frame: TypedFrame<PipelineFrame<I, C>>, parker: Infallible) {
        match parker {}
    }

    /// A dead chain, or a rejected one killed meanwhile, ends as cancelled; a rejected live one as
    /// failed.
    fn abandoned(&mut self, alive: bool) -> Outcome {
        if alive {
            Outcome::Failed("could not enqueue the next pipeline stage".into())
        } else {
            Outcome::Cancelled
        }
    }

    fn failed(&mut self, error: FrameError) -> Outcome {
        match error {
            FrameError::Cancelled => Outcome::Cancelled,
            FrameError::Failed(failure) => Outcome::Failed(failure),
        }
    }

    fn take_terminal(&mut self, outcome: Outcome) -> Self::AfterRecycle {
        (outcome, self.outcome.take(), self.completion.take())
    }

    fn after_recycle((outcome, slot, completion): Self::AfterRecycle) {
        Self::report_terminal(outcome, slot, completion);
    }

    /// Rewinds the chain to its first stage, with the first stage's routing, and drops its payload.
    fn reset(&mut self, header: &mut FrameHeader) {
        self.abandon();
        if let Some((_, hash)) = rewind(&mut self.stage, self.first_hash, |last_stage| {
            let policy = (0..=last_stage)
                .any(|stage| self.chain.route(stage).1.is_some())
                .then(|| self.chain.route(0).1.unwrap_or_default());
            if let Some(policy) = policy {
                header.set_routing_policy(policy);
            }
            policy
        }) {
            header.set_routing_hash(hash);
        }
        self.chain.clear();
        clear_disposition(&mut self.filtered, &mut self.cancelled);
    }
}

impl<I, C> Drop for PipelineStepper<I, C> {
    fn drop(&mut self) {
        self.abandon();
    }
}

impl<I, C: Chain<Input = I>> fmt::Debug for PipelineStepper<I, C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PipelineFrame")
            .field("stage", &self.stage)
            .field("stage_count", &C::STAGES)
            .finish_non_exhaustive()
    }
}

/// A pipeline definition: the chain of stages `C` from `C::Input` to the current output
/// `C::Output`.
///
/// Each method consumes the builder and returns the extended one; clone a builder to branch a shared
/// prefix into several pipelines.
pub struct PipelineBuilder<C: Chain> {
    chain: C,
    /// A filter on the output, for the stage that takes it.
    filter: Option<Filter<C::Output>>,
}

impl<C: Chain> Clone for PipelineBuilder<C> {
    fn clone(&self) -> Self {
        Self {
            chain: self.chain.empty(),
            filter: self.filter.clone(),
        }
    }
}

impl<C: Chain> PipelineBuilder<C> {
    /// Drops values for which `predicate` is false, ending their chains as
    /// [filtered](Outcome::Filtered). Repeated filters must all pass. A filter before the first
    /// stage runs in the first stage.
    pub fn filter_output(
        mut self,
        predicate: impl Fn(&C::Output) -> bool + Send + Sync + 'static,
    ) -> Self {
        self.filter = Some(match self.filter.take() {
            Some(first) => Arc::new(move |value| first(value) && predicate(value)),
            None => Arc::new(predicate),
        });
        self
    }

    /// Appends a stage that may run in parallel across chains.
    pub fn fan_out<N: Send + 'static>(
        self,
        function: impl Fn(C::Output) -> N + Send + Sync + 'static,
    ) -> PipelineBuilder<impl Chain<Input = C::Input, Output = N>> {
        self.append(StagePlacement::Unrouted { ordered: false }, move |value| {
            Ok(function(value))
        })
    }

    /// Like [`fan_out`](Self::fan_out), for a stage routed by `policy`, with the CPU that ran the
    /// stage before it as the origin. The next stage without a policy is routed anywhere.
    pub fn fan_out_routed<N: Send + 'static>(
        self,
        policy: RoutingPolicy,
        function: impl Fn(C::Output) -> N + Send + Sync + 'static,
    ) -> PipelineBuilder<impl Chain<Input = C::Input, Output = N>> {
        self.append(StagePlacement::Routed(policy), move |value| {
            Ok(function(value))
        })
    }

    /// Appends a stage that runs in order across the chains of a pipeline.
    pub fn fan_in<N: Send + 'static>(
        self,
        function: impl Fn(C::Output) -> N + Send + Sync + 'static,
    ) -> PipelineBuilder<impl Chain<Input = C::Input, Output = N>> {
        self.append(StagePlacement::Unrouted { ordered: true }, move |value| {
            Ok(function(value))
        })
    }

    /// Like [`fan_out`](Self::fan_out), for a stage that can fail or cancel its chain.
    pub fn try_fan_out<N: Send + 'static>(
        self,
        function: impl Fn(C::Output) -> Result<N, FrameError> + Send + Sync + 'static,
    ) -> PipelineBuilder<impl Chain<Input = C::Input, Output = N>> {
        self.append(StagePlacement::Unrouted { ordered: false }, function)
    }

    /// Like [`fan_out_routed`](Self::fan_out_routed), for a stage that can fail or cancel its chain.
    pub fn try_fan_out_routed<N: Send + 'static>(
        self,
        policy: RoutingPolicy,
        function: impl Fn(C::Output) -> Result<N, FrameError> + Send + Sync + 'static,
    ) -> PipelineBuilder<impl Chain<Input = C::Input, Output = N>> {
        self.append(StagePlacement::Routed(policy), function)
    }

    /// Like [`fan_in`](Self::fan_in), for a stage that can fail or cancel its chain.
    pub fn try_fan_in<N: Send + 'static>(
        self,
        function: impl Fn(C::Output) -> Result<N, FrameError> + Send + Sync + 'static,
    ) -> PipelineBuilder<impl Chain<Input = C::Input, Output = N>> {
        self.append(StagePlacement::Unrouted { ordered: true }, function)
    }

    fn append<N, F>(
        self,
        placement: StagePlacement<RoutingPolicy>,
        function: F,
    ) -> PipelineBuilder<ChainStep<C, F, N>>
    where
        N: Send + 'static,
        F: Fn(C::Output) -> Result<N, FrameError> + Send + Sync + 'static,
    {
        let (ordered, policy) = stage_placement(placement);
        PipelineBuilder {
            chain: ChainStep {
                prev: self.chain,
                function: Arc::new(function),
                filter: self.filter,
                ordered,
                policy,
                value: None,
            },
            filter: None,
        }
    }

    /// Binds the pipeline to `sink` with a consumer that may run in parallel across chains.
    ///
    /// Returns the pool that hands out chains. Every chain dies with `kill_switch`.
    pub fn compose_fanned_out<K: Fn(C::Output) + Send + Sync + 'static>(
        &self,
        sink: Arc<dyn FrameSink>,
        consumer: K,
        kill_switch: Arc<AtomicBool>,
    ) -> FrameManager<C::Input, PipelineFrame<C::Input, impl Chain<Input = C::Input> + use<C, K>>>
    {
        self.compose(sink, consumer, false, kill_switch)
    }

    /// Binds the pipeline to `sink` with a consumer that runs in order across chains.
    ///
    /// Returns the pool that hands out chains. Every chain dies with `kill_switch`.
    pub fn compose_fanned_in<K: Fn(C::Output) + Send + Sync + 'static>(
        &self,
        sink: Arc<dyn FrameSink>,
        consumer: K,
        kill_switch: Arc<AtomicBool>,
    ) -> FrameManager<C::Input, PipelineFrame<C::Input, impl Chain<Input = C::Input> + use<C, K>>>
    {
        self.compose(sink, consumer, true, kill_switch)
    }

    /// Binds the pipeline to `sink` with a consumer whose ordering is controlled by `terminal_ordered`.
    pub fn compose<K: Fn(C::Output) + Send + Sync + 'static>(
        &self,
        sink: Arc<dyn FrameSink>,
        consumer: K,
        terminal_ordered: bool,
        kill_switch: Arc<AtomicBool>,
    ) -> FrameManager<C::Input, PipelineFrame<C::Input, impl Chain<Input = C::Input> + use<C, K>>>
    {
        self.compose_reading(sink, consumer, terminal_ordered, kill_switch, system_cpu)
    }

    /// [`compose`](Self::compose) with the CPU the factory and the routed stages read from `cpu`.
    pub fn compose_reading<K: Fn(C::Output) + Send + Sync + 'static>(
        &self,
        sink: Arc<dyn FrameSink>,
        consumer: K,
        terminal_ordered: bool,
        kill_switch: Arc<AtomicBool>,
        cpu: CpuReader,
    ) -> FrameManager<C::Input, PipelineFrame<C::Input, impl Chain<Input = C::Input> + use<C, K>>>
    {
        let chain = self
            .clone()
            .append(
                StagePlacement::Unrouted {
                    ordered: terminal_ordered,
                },
                move |value| {
                    consumer(value);
                    Ok(())
                },
            )
            .chain;

        // Each chain draws one seed per stage after the first, so no two chains share a stage seed.
        let span = (C::STAGES as u64).max(1);
        let create_seeds = Arc::new(AtomicU64::new(random::next_u64()));
        let replace_seeds = Arc::clone(&create_seeds);
        // The manager's owner calls both closures, one at a time, so a draw is a load and a store.
        fn draw(seeds: &AtomicU64, span: u64) -> u64 {
            let seed = seeds.load(Ordering::Relaxed);
            seeds.store(next_seed(seed, span), Ordering::Relaxed);
            seed
        }

        let mut manager = FrameManager::new();
        let recycler = manager.recycler();
        let factory = FrameFactory::with_origin(
            cpu(),
            move |id_hash, input| {
                PipelineFrame::chain(
                    id_hash,
                    input,
                    chain.empty(),
                    Arc::clone(&sink),
                    recycler.clone(),
                    Arc::clone(&kill_switch),
                    draw(&create_seeds, span),
                    cpu,
                )
            },
            move |input, frame: &mut TypedFrame<PipelineFrame<C::Input, _>>| {
                frame.stepper.refill(input, draw(&replace_seeds, span));
            },
        );
        manager
            .set_factory(factory)
            .expect("a new FrameManager has no factory");
        manager
    }
}

#[cfg(test)]
#[path = "../../tests/unit/frames/pipeline.rs"]
mod tests;
