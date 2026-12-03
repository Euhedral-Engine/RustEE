use super::{
    Failure, FrameError, FrameHeader, NextStep, StepFrame, Stepper, TypedFrame, randomized_hash,
};
use crate::generics::FrameSink;
use crate::impls::{FrameFactory, FrameManager, Recycler};
use crate::ingest::OutcomeSlot;
use crate::internal::random;
use std::any::Any;
use std::convert::Infallible;
use std::fmt;
use std::marker::PhantomData;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// Where a chain keeps the value between two stages: an `Option<T>` the stage that makes the value
/// fills and the stage that uses it empties, so a chain allocates its slots once, not per stage.
type Slot = Box<dyn Any + Send>;
/// Takes the value from the first slot and puts the result in the second.
type StageFn = Arc<
    dyn Fn(&mut (dyn Any + Send), &mut (dyn Any + Send)) -> Result<(), FrameError> + Send + Sync,
>;
type Filter = Arc<dyn Fn(&(dyn Any + Send)) -> bool + Send + Sync>;
/// Takes the output from its slot.
type Terminal = Box<dyn Fn(&mut (dyn Any + Send)) + Send + Sync>;

/// How to make and empty the slot of one value type.
#[derive(Clone, Copy)]
struct SlotKind {
    make: fn() -> Slot,
    clear: fn(&mut (dyn Any + Send)),
}

impl SlotKind {
    fn of<T: Send + 'static>() -> Self {
        Self {
            make: || Box::new(None::<T>),
            clear: |slot| *downcast_mut::<Option<T>>(slot) = None,
        }
    }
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

#[derive(Clone)]
struct Stage {
    /// `None` passes the value through unchanged.
    function: Option<StageFn>,
    ordered: bool,
    filter: Option<Filter>,
}

/// What every chain of one composed pipeline shares.
struct Definition {
    /// The transforms, then the terminal stage that hands the output to `consumer`.
    stages: Box<[Stage]>,
    /// The slot of the input and then of the output of each transforming stage.
    slots: Box<[SlotKind]>,
    consumer: Terminal,
    sink: Arc<dyn FrameSink>,
}

/// One run of a typed, multi-stage pipeline whose stages are scheduled one after another.
///
/// Build a pipeline with [`builder`](Self::builder), add stages with
/// [`fan_out`](PipelineBuilder::fan_out) or [`fan_in`](PipelineBuilder::fan_in), and bind it to a
/// sink and a final consumer with [`compose_fanned_out`](PipelineBuilder::compose_fanned_out) or
/// [`compose_fanned_in`](PipelineBuilder::compose_fanned_in). That returns a [`FrameManager`] that
/// hands out chains: [`get_or_create`](FrameManager::get_or_create) takes the input, and the chain is
/// then dispatched like any other frame.
///
/// A chain is one frame that steps through its stages, offering itself to the sink after each. A
/// fan-in stage stays ordered with the other chains of its pipeline; a fan-out stage may run in
/// parallel with them.
///
/// When the chain ends (consumed, filtered, cancelled or failed) it clears its payload and returns
/// to its pool, then reports its [`Outcome`].
///
/// ```
/// use euhedral_core::frames::{FrameBox, FrameError, PipelineFrame};
/// use euhedral_core::generics::FrameSink;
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
/// let mut frame: FrameBox = chains.get_or_create(21).into_box();
/// loop {
///     match frame.execute() {
///         Ok(()) | Err(FrameError::Cancelled) => frame.do_finally(),
///         Err(error) => frame.do_finally_with_error(error),
///     }
///     let Some(next) = sink.0.lock().unwrap().pop_front() else { break };
///     frame = next;
/// }
/// assert_eq!(*output.lock().unwrap(), ["result=42"]);
/// ```
pub type PipelineFrame<I> = StepFrame<PipelineStepper<I>>;

/// The stage state machine of a [`PipelineFrame`].
pub struct PipelineStepper<I: Send + 'static> {
    definition: Arc<Definition>,
    /// The seed of the routing hashes of the stages after the first: stage `n` takes `routing_seed + n - 1`.
    routing_seed: u64,
    /// The first stage's routing hash, saved while the chain is on a later stage.
    first_hash: u64,
    stage: usize,
    slots: Box<[Slot]>,
    /// The slot holding the value the chain runs on.
    cursor: usize,
    filtered: bool,
    cancelled: bool,
    /// Where this run's outcome goes, and what runs after it is there.
    outcome: Option<Arc<OutcomeSlot>>,
    completion: Option<Arc<dyn Fn() + Send + Sync>>,
    input: PhantomData<fn(I)>,
}

impl<I: Send + 'static> PipelineFrame<I> {
    /// Starts a pipeline definition taking `I`.
    pub fn builder() -> PipelineBuilder<I, I> {
        PipelineBuilder {
            stages: Vec::new(),
            slots: vec![SlotKind::of::<I>()],
            filter: None,
            types: PhantomData,
        }
    }

    fn chain(
        id_hash: u64,
        input: I,
        definition: Arc<Definition>,
        recycler: Recycler<PipelineFrame<I>>,
        kill_switch: Arc<AtomicBool>,
        routing_seed: u64,
    ) -> TypedFrame<Self> {
        let mut header = FrameHeader::with_kill_switch(id_hash, Some(kill_switch));
        if !definition.stages[0].ordered {
            header.randomize_hash(ROOT_SEED);
        }
        let mut stepper = PipelineStepper {
            routing_seed,
            first_hash: id_hash,
            slots: definition.slots.iter().map(|kind| (kind.make)()).collect(),
            definition,
            stage: 0,
            cursor: 0,
            filtered: false,
            cancelled: false,
            outcome: None,
            completion: None,
            input: PhantomData,
        };
        stepper.fill(input);
        StepFrame::new(header, stepper, recycler)
    }

    /// The index of the stage the chain runs next; the last stage is the consumer.
    pub fn stage(&self) -> usize {
        self.stepper.stage
    }

    /// The number of scheduled stages, the consumer included.
    pub fn stage_count(&self) -> usize {
        self.stepper.definition.stages.len()
    }

    /// Publishes this run's outcome to `outcome`, if any, and then runs `completion`. A run dropped
    /// or recycled before it ends publishes [`Outcome::Cancelled`] and does not run `completion`.
    pub(crate) fn report_to(
        &mut self,
        outcome: Option<Arc<OutcomeSlot>>,
        completion: Arc<dyn Fn() + Send + Sync>,
    ) {
        self.stepper.outcome = outcome;
        self.stepper.completion = Some(completion);
    }
}

impl<I: Send + 'static> PipelineStepper<I> {
    fn refill(&mut self, input: I, routing_seed: u64) {
        self.fill(input);
        self.routing_seed = routing_seed;
    }

    fn fill(&mut self, input: I) {
        *downcast_mut::<Option<I>>(&mut *self.slots[0]) = Some(input);
    }

    /// The routing hash of `stage`, which is after the first: the chain's id hash if the stage is
    /// ordered, else the id hash randomized with the stage's seed.
    fn routing_hash_of(&self, stage: usize, id_hash: u64) -> u64 {
        if self.definition.stages[stage].ordered {
            id_hash
        } else {
            randomized_hash(id_hash, self.routing_seed.wrapping_add(stage as u64 - 1))
        }
    }

    fn is_terminal(&self) -> bool {
        self.stage + 1 == self.definition.stages.len()
    }

    /// Ends a run that will not report its outcome as cancelled.
    fn abandon(&mut self) {
        if let Some(outcome) = self.outcome.take() {
            outcome.finish(Outcome::Cancelled);
        }
        self.completion = None;
    }
}

impl<I: Send + 'static> Stepper for PipelineStepper<I> {
    type Terminal = Outcome;
    type Parker = Infallible;
    type AfterRecycle = (
        Outcome,
        Option<Arc<OutcomeSlot>>,
        Option<Arc<dyn Fn() + Send + Sync>>,
    );

    /// Runs the current stage: transforms the value, filters it, and passes it to the next stage or,
    /// on the last stage, to the consumer.
    fn execute_step(&mut self) -> Result<(), FrameError> {
        let stage = &self.definition.stages[self.stage];
        if let Some(function) = &stage.function {
            let (before, after) = self.slots.split_at_mut(self.cursor + 1);
            function(&mut *before[self.cursor], &mut *after[0]).inspect_err(|error| {
                self.cancelled = error.is_cancelled();
            })?;
            self.cursor += 1;
        }
        let terminal = self.is_terminal();
        let result = &mut *self.slots[self.cursor];
        if let Some(filter) = &stage.filter
            && !filter(&*result)
        {
            self.filtered = true;
            return Ok(());
        }
        if terminal {
            (self.definition.consumer)(result);
        }
        Ok(())
    }

    /// Ends the chain if it was cancelled, filtered or consumed; otherwise moves to the next stage.
    fn next_step(&mut self, header: &FrameHeader) -> NextStep<Self> {
        if self.cancelled {
            NextStep::Finish(Outcome::Cancelled)
        } else if self.filtered {
            NextStep::Finish(Outcome::Filtered)
        } else if self.is_terminal() {
            NextStep::Finish(Outcome::Success)
        } else {
            if self.stage == 0 {
                self.first_hash = header.routing_hash();
            }
            self.stage += 1;
            NextStep::Advance {
                routing_hash: self.routing_hash_of(self.stage, header.id_hash()),
                placement: None,
            }
        }
    }

    fn sink(&self) -> Arc<dyn FrameSink> {
        Arc::clone(&self.definition.sink)
    }

    fn park(_frame: TypedFrame<PipelineFrame<I>>, parker: Infallible) {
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
        if let Some(slot) = slot {
            slot.finish(outcome);
        }
        if let Some(completion) = completion {
            completion();
        }
    }

    /// Rewinds the chain to its first stage and drops its payload.
    fn reset(&mut self, header: &mut FrameHeader) {
        self.abandon();
        if self.stage != 0 {
            self.stage = 0;
            header.set_routing_hash(self.first_hash);
        }
        self.cursor = 0;
        for (slot, kind) in self.slots.iter_mut().zip(self.definition.slots.iter()) {
            (kind.clear)(&mut **slot);
        }
        self.filtered = false;
        self.cancelled = false;
    }
}

impl<I: Send + 'static> Drop for PipelineStepper<I> {
    fn drop(&mut self) {
        self.abandon();
    }
}

impl<I: Send + 'static> fmt::Debug for PipelineStepper<I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PipelineFrame")
            .field("stage", &self.stage)
            .field("stage_count", &self.definition.stages.len())
            .finish_non_exhaustive()
    }
}

/// A pipeline definition from input `I` to the current output `O`.
///
/// Each method consumes the builder and returns the extended one; clone a builder to branch a shared
/// prefix into several pipelines.
pub struct PipelineBuilder<I, O> {
    stages: Vec<Stage>,
    slots: Vec<SlotKind>,
    /// A filter on the input, waiting for the first stage.
    filter: Option<Filter>,
    types: PhantomData<fn(I) -> O>,
}

impl<I, O> Clone for PipelineBuilder<I, O> {
    fn clone(&self) -> Self {
        Self {
            stages: self.stages.clone(),
            slots: self.slots.clone(),
            filter: self.filter.clone(),
            types: PhantomData,
        }
    }
}

impl<I: Send + 'static, O: Send + 'static> PipelineBuilder<I, O> {
    /// Drops values for which `predicate` is false, ending their chains as
    /// [filtered](Outcome::Filtered). Repeated filters must all pass.
    pub fn filter_output(mut self, predicate: impl Fn(&O) -> bool + Send + Sync + 'static) -> Self {
        let predicate: Filter = Arc::new(move |slot| {
            let value = downcast_ref::<Option<O>>(slot).as_ref();
            predicate(value.unwrap_or_else(|| unreachable!("a filter sees the value of its stage")))
        });
        let slot = match self.stages.last_mut() {
            Some(last) => &mut last.filter,
            None => &mut self.filter,
        };
        *slot = Some(match slot.take() {
            Some(first) => Arc::new(move |value| first(value) && predicate(value)),
            None => predicate,
        });
        self
    }

    /// Appends a stage that may run in parallel across chains.
    pub fn fan_out<N: Send + 'static>(
        self,
        function: impl Fn(O) -> N + Send + Sync + 'static,
    ) -> PipelineBuilder<I, N> {
        self.append(false, move |value| Ok(function(value)))
    }

    /// Appends a stage that runs in order across the chains of a pipeline.
    pub fn fan_in<N: Send + 'static>(
        self,
        function: impl Fn(O) -> N + Send + Sync + 'static,
    ) -> PipelineBuilder<I, N> {
        self.append(true, move |value| Ok(function(value)))
    }

    /// Like [`fan_out`](Self::fan_out), for a stage that can fail or cancel its chain.
    pub fn try_fan_out<N: Send + 'static>(
        self,
        function: impl Fn(O) -> Result<N, FrameError> + Send + Sync + 'static,
    ) -> PipelineBuilder<I, N> {
        self.append(false, function)
    }

    /// Like [`fan_in`](Self::fan_in), for a stage that can fail or cancel its chain.
    pub fn try_fan_in<N: Send + 'static>(
        self,
        function: impl Fn(O) -> Result<N, FrameError> + Send + Sync + 'static,
    ) -> PipelineBuilder<I, N> {
        self.append(true, function)
    }

    fn append<N: Send + 'static>(
        mut self,
        ordered: bool,
        function: impl Fn(O) -> Result<N, FrameError> + Send + Sync + 'static,
    ) -> PipelineBuilder<I, N> {
        if let Some(filter) = self.filter.take() {
            self.stages.push(Stage {
                function: None,
                ordered,
                filter: Some(filter),
            });
        }
        let function: StageFn = Arc::new(move |input, output| {
            let Some(value) = downcast_mut::<Option<O>>(input).take() else {
                return Err(FrameError::failed("pipeline stage ran without its input"));
            };
            *downcast_mut::<Option<N>>(output) = Some(function(value)?);
            Ok(())
        });
        self.slots.push(SlotKind::of::<N>());
        self.stages.push(Stage {
            function: Some(function),
            ordered,
            filter: None,
        });
        PipelineBuilder {
            stages: self.stages,
            slots: self.slots,
            filter: None,
            types: PhantomData,
        }
    }

    /// Binds the pipeline to `sink` with a consumer that may run in parallel across chains.
    ///
    /// Returns the pool that hands out chains. Every chain dies with `kill_switch`.
    pub fn compose_fanned_out(
        &self,
        sink: Arc<dyn FrameSink>,
        consumer: impl Fn(O) + Send + Sync + 'static,
        kill_switch: Arc<AtomicBool>,
    ) -> FrameManager<I, PipelineFrame<I>> {
        self.compose(sink, consumer, false, kill_switch)
    }

    /// Binds the pipeline to `sink` with a consumer that runs in order across chains.
    ///
    /// Returns the pool that hands out chains. Every chain dies with `kill_switch`.
    pub fn compose_fanned_in(
        &self,
        sink: Arc<dyn FrameSink>,
        consumer: impl Fn(O) + Send + Sync + 'static,
        kill_switch: Arc<AtomicBool>,
    ) -> FrameManager<I, PipelineFrame<I>> {
        self.compose(sink, consumer, true, kill_switch)
    }

    fn compose(
        &self,
        sink: Arc<dyn FrameSink>,
        consumer: impl Fn(O) + Send + Sync + 'static,
        terminal_ordered: bool,
        kill_switch: Arc<AtomicBool>,
    ) -> FrameManager<I, PipelineFrame<I>> {
        let mut stages = self.stages.clone();
        stages.push(Stage {
            function: None,
            ordered: terminal_ordered,
            filter: self.filter.clone(),
        });
        let definition = Arc::new(Definition {
            stages: stages.into(),
            slots: self.slots.clone().into(),
            consumer: Box::new(move |slot| {
                let output = downcast_mut::<Option<O>>(slot).take();
                consumer(
                    output.unwrap_or_else(|| unreachable!("the consumer's stage filled its slot")),
                );
            }),
            sink,
        });

        // Each chain draws one seed per stage after the first, so no two chains share a stage seed.
        let span = (definition.stages.len() as u64 - 1).max(1);
        let create_seeds = Arc::new(AtomicU64::new(random::next_u64()));
        let replace_seeds = Arc::clone(&create_seeds);
        // The manager's owner calls both closures, one at a time, so a draw is a load and a store.
        fn draw(seeds: &AtomicU64, span: u64) -> u64 {
            let seed = seeds.load(Ordering::Relaxed);
            seeds.store(seed.wrapping_add(span), Ordering::Relaxed);
            seed
        }

        let mut manager = FrameManager::new();
        let recycler = manager.recycler();
        let factory = FrameFactory::new(
            move |id_hash, input| {
                PipelineFrame::chain(
                    id_hash,
                    input,
                    Arc::clone(&definition),
                    recycler.clone(),
                    Arc::clone(&kill_switch),
                    draw(&create_seeds, span),
                )
            },
            move |input, chain: &mut TypedFrame<PipelineFrame<I>>| {
                chain.stepper.refill(input, draw(&replace_seeds, span));
            },
        );
        manager
            .set_factory(factory)
            .expect("a new FrameManager has no factory");
        manager
    }
}

fn downcast_mut<T: 'static>(slot: &mut (dyn Any + Send)) -> &mut T {
    slot.downcast_mut()
        .unwrap_or_else(|| unreachable!("the builder types every slot"))
}

fn downcast_ref<T: 'static>(value: &(dyn Any + Send)) -> &T {
    value
        .downcast_ref()
        .unwrap_or_else(|| unreachable!("the builder types every slot"))
}

#[cfg(test)]
mod tests;
