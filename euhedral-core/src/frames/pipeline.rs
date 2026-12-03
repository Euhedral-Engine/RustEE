use super::{
    Failure, FrameError, FrameHeader, NextStep, Parker, StepFrame, Stepper, TypedFrame,
    randomized_hash,
};
use crate::generics::FrameSink;
use crate::impls::{FrameFactory, FrameManager, Recycler};
use crate::internal::random;
use std::any::Any;
use std::fmt;
use std::marker::PhantomData;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

type Value = Box<dyn Any + Send>;
type StageFn = Arc<dyn Fn(Value) -> Result<Value, FrameError> + Send + Sync>;
type Filter = Arc<dyn Fn(&(dyn Any + Send)) -> bool + Send + Sync>;
type Terminal = Box<dyn Fn(Value) + Send + Sync>;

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
/// A chain is one frame that steps through its stages. Each execution runs the current stage. When
/// it finishes, the chain moves to the next stage, takes that stage's routing hash, and offers itself
/// to the sink, so each stage, and the final consumer, is scheduled separately. A fan-in stage keeps
/// the chain's id hash and stays ordered with the other chains of its pipeline; a fan-out stage gets
/// its own routing hash and may run in parallel with them.
///
/// When the chain ends (consumed, filtered, cancelled or failed) it clears its payload and returns
/// to its pool, then reports its [`Outcome`] to the observer and runs the completion, in that order.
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
    /// The routing hash of each stage; the first is current only while the chain is on another stage.
    routing: Box<[u64]>,
    stage: usize,
    data: Option<Value>,
    filtered: bool,
    cancelled: bool,
    input: PhantomData<fn(I)>,
}

impl<I: Send + 'static> PipelineFrame<I> {
    /// Starts a pipeline definition taking `I`.
    pub fn builder() -> PipelineBuilder<I, I> {
        PipelineBuilder {
            stages: Vec::new(),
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
            routing: vec![id_hash; definition.stages.len()].into(),
            definition,
            stage: 0,
            data: Some(Box::new(input)),
            filtered: false,
            cancelled: false,
            input: PhantomData,
        };
        stepper.route(id_hash, routing_seed);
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
}

impl<I: Send + 'static> PipelineStepper<I> {
    /// Gives the stages after the first their routing hashes. The first stage's is the header's,
    /// which the factory owns.
    fn route(&mut self, id_hash: u64, routing_seed: u64) {
        for (index, stage) in self.definition.stages.iter().enumerate().skip(1) {
            let seed = routing_seed.wrapping_add(index as u64 - 1);
            self.routing[index] = if stage.ordered {
                id_hash
            } else {
                randomized_hash(id_hash, seed)
            };
        }
    }

    fn refill(&mut self, id_hash: u64, input: I, routing_seed: u64) {
        self.data = Some(Box::new(input));
        self.route(id_hash, routing_seed);
    }

    fn is_terminal(&self) -> bool {
        self.stage + 1 == self.definition.stages.len()
    }
}

impl<I: Send + 'static> Stepper for PipelineStepper<I> {
    type Parker = NoPark;
    type Terminal = Outcome;

    /// Runs the current stage: transforms the value, filters it, and passes it to the next stage or,
    /// on the last stage, to the consumer.
    fn execute_step(&mut self) -> Result<(), FrameError> {
        let stage = &self.definition.stages[self.stage];
        let Some(value) = self.data.take() else {
            return Err(FrameError::failed("pipeline stage ran without its input"));
        };
        let result = match &stage.function {
            None => value,
            Some(function) => function(value).inspect_err(|error| {
                self.cancelled = error.is_cancelled();
            })?,
        };
        if let Some(filter) = &stage.filter
            && !filter(&*result)
        {
            self.filtered = true;
            return Ok(());
        }
        if self.is_terminal() {
            (self.definition.consumer)(result);
        } else {
            self.data = Some(result);
        }
        Ok(())
    }

    /// Ends the chain if it was killed, cancelled, filtered or consumed; otherwise moves to the next
    /// stage.
    fn next_step(&mut self, header: &FrameHeader, alive: bool) -> NextStep<Self> {
        if !alive || self.cancelled {
            NextStep::Finish(Outcome::Cancelled)
        } else if self.filtered {
            NextStep::Finish(Outcome::Filtered)
        } else if self.is_terminal() {
            NextStep::Finish(Outcome::Success)
        } else {
            self.routing[self.stage] = header.routing_hash();
            self.stage += 1;
            NextStep::Advance {
                routing_hash: self.routing[self.stage],
            }
        }
    }

    fn sink(&self) -> Arc<dyn FrameSink> {
        Arc::clone(&self.definition.sink)
    }

    /// A rejected chain ends as cancelled if it has been killed meanwhile, and as failed otherwise.
    fn refused(&mut self, alive: bool) -> Outcome {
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

    /// Rewinds the chain to its first stage and drops its payload.
    fn reset(&mut self, header: &mut FrameHeader) {
        if self.stage != 0 {
            self.stage = 0;
            header.set_routing_hash(self.routing[0]);
        }
        self.data = None;
        self.filtered = false;
        self.cancelled = false;
    }
}

/// The parker of a pipeline, which never parks.
pub enum NoPark {}

impl<I: Send + 'static> Parker<PipelineStepper<I>> for NoPark {
    fn park(self, _frame: TypedFrame<PipelineFrame<I>>) {
        match self {}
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
    /// A filter on the input, waiting for the first stage.
    filter: Option<Filter>,
    types: PhantomData<fn(I) -> O>,
}

impl<I, O> Clone for PipelineBuilder<I, O> {
    fn clone(&self) -> Self {
        Self {
            stages: self.stages.clone(),
            filter: self.filter.clone(),
            types: PhantomData,
        }
    }
}

impl<I: Send + 'static, O: Send + 'static> PipelineBuilder<I, O> {
    /// Drops values for which `predicate` is false, ending their chains as
    /// [filtered](Outcome::Filtered). Repeated filters must all pass.
    pub fn filter_output(mut self, predicate: impl Fn(&O) -> bool + Send + Sync + 'static) -> Self {
        let predicate: Filter = Arc::new(move |value| predicate(downcast_ref(value)));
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
        let function: StageFn =
            Arc::new(move |value| function(downcast(value)).map(|next| Box::new(next) as Value));
        self.stages.push(Stage {
            function: Some(function),
            ordered,
            filter: None,
        });
        PipelineBuilder {
            stages: self.stages,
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
            consumer: Box::new(move |value| consumer(downcast(value))),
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
                let id_hash = chain.header().id_hash();
                chain
                    .stepper
                    .refill(id_hash, input, draw(&replace_seeds, span));
            },
        );
        manager
            .set_factory(factory)
            .expect("a new FrameManager has no factory");
        manager
    }
}

fn downcast<T: 'static>(value: Value) -> T {
    *value
        .downcast()
        .unwrap_or_else(|_| unreachable!("the builder types every stage's input"))
}

fn downcast_ref<T: 'static>(value: &(dyn Any + Send)) -> &T {
    value
        .downcast_ref()
        .unwrap_or_else(|| unreachable!("the builder types every stage's input"))
}

#[cfg(test)]
mod tests;
