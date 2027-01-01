//! Black-box validation and boundary tests for [`AsyncIoOptions`] and [`AsyncIo::options`].
#![cfg(all(
    feature = "async-io",
    any(target_os = "linux", target_os = "android", windows)
))]

use std::io;
use std::time::Duration;

use euhedral_core::generics::KeyPacing;
use euhedral_data_structures::queues::queue_utils::MAX_SIZE as MAX_QUEUE_SIZE;
use euhedral_graph::Clock;
use euhedral_io::{
    AsyncIo, AsyncIoOptions, DEFAULT_ATTEMPTS_PER_POLL, DEFAULT_CANCEL_RESERVE_DIVISOR,
    DEFAULT_CQ_MULTIPLIER, DEFAULT_EPOLL_EVENTS, DEFAULT_FRAME_POOL_CAPACITY, DEFAULT_IOCP_BATCH,
    DEFAULT_IORING_FLUSH_ENTRIES, DEFAULT_MAX_OPS_PER_SLAB, DEFAULT_MAX_RINGS,
    DEFAULT_OPEN_BACKOFF_BASE, DEFAULT_OPEN_BACKOFF_MAX, DEFAULT_PIECE, DEFAULT_PIECES_PER_TURN,
    DEFAULT_POLL_PACING_BASE, DEFAULT_POLL_PACING_MAX, DEFAULT_RETRY_BACKSTOP,
    DEFAULT_RING_ENTRIES, DEFAULT_SLAB_MAX_CHUNK, DEFAULT_SLAB_MIN_CHUNK,
    DEFAULT_WORK_POOL_CHUNK_SIZE, MAX_CQ_MULTIPLIER, MAX_EPOLL_EVENTS, MAX_FRAME_POOL_CAPACITY,
    MAX_IOCP_BATCH, MAX_MAX_RINGS, MAX_OPS_PER_SLAB, MAX_PIECE, MAX_RING_ENTRIES, MIN_OPS_PER_SLAB,
};

fn assert_invalid(options: AsyncIoOptions, field: &str, rejected: &str) {
    let err = AsyncIo::open_with_options(options)
        .expect_err("expected InvalidInput for out-of-range option");
    assert_eq!(
        err.kind(),
        io::ErrorKind::InvalidInput,
        "expected InvalidInput for {field} ({rejected}), got {err:?}"
    );
    let msg = err.to_string();
    assert!(
        msg.contains(field),
        "error message {msg:?} must name field {field:?}"
    );
    assert!(
        msg.contains(rejected),
        "error message {msg:?} must include rejected value {rejected:?}"
    );
}

#[test]
fn defaults_match_documented_constants_and_round_trip_through_options() {
    let io = AsyncIo::open().expect("open with default options");
    let opts = io.options();
    assert!(opts.windows_ioring);
    assert_eq!(opts.positional_io, cfg!(target_os = "android"));
    assert_eq!(opts.read_piece, DEFAULT_PIECE);
    assert_eq!(opts.send_piece, DEFAULT_PIECE);
    assert_eq!(opts.write_piece, DEFAULT_PIECE);
    assert_eq!(opts.attempts_per_poll, DEFAULT_ATTEMPTS_PER_POLL);
    assert_eq!(opts.pieces_per_turn, DEFAULT_PIECES_PER_TURN);
    assert!(opts.dead_letters.is_none());
    assert_eq!(opts.partitions, None);
    assert_eq!(opts.ring_entries, DEFAULT_RING_ENTRIES);
    assert_eq!(opts.cq_multiplier, DEFAULT_CQ_MULTIPLIER);
    assert_eq!(opts.cancel_reserve_divisor, DEFAULT_CANCEL_RESERVE_DIVISOR);
    assert_eq!(opts.max_rings, DEFAULT_MAX_RINGS);
    assert_eq!(opts.max_ops_per_slab, DEFAULT_MAX_OPS_PER_SLAB);
    assert_eq!(opts.slab_min_chunk, DEFAULT_SLAB_MIN_CHUNK);
    assert_eq!(opts.slab_max_chunk, DEFAULT_SLAB_MAX_CHUNK);
    assert_eq!(opts.work_pool_chunk_size, DEFAULT_WORK_POOL_CHUNK_SIZE);
    assert_eq!(opts.frame_pool_capacity, DEFAULT_FRAME_POOL_CAPACITY);
    assert_eq!(opts.retry_backstop, DEFAULT_RETRY_BACKSTOP);
    assert_eq!(opts.poll_pacing_base, DEFAULT_POLL_PACING_BASE);
    assert_eq!(opts.poll_pacing_max, DEFAULT_POLL_PACING_MAX);
    assert_eq!(opts.poll_pacing_base, KeyPacing::BASE_WINDOW);
    assert_eq!(opts.poll_pacing_max, KeyPacing::MAX_WINDOW);
    assert_eq!(opts.iocp_batch, DEFAULT_IOCP_BATCH);
    assert_eq!(opts.ioring_flush_entries, DEFAULT_IORING_FLUSH_ENTRIES);
    assert_eq!(opts.epoll_events, DEFAULT_EPOLL_EVENTS);
    assert_eq!(opts.open_backoff_base, DEFAULT_OPEN_BACKOFF_BASE);
    assert_eq!(opts.open_backoff_max, DEFAULT_OPEN_BACKOFF_MAX);
}

#[test]
fn rejects_invalid_existing_piece_and_budget_options() {
    assert_invalid(
        AsyncIoOptions {
            read_piece: 0,
            ..AsyncIoOptions::default()
        },
        "read_piece",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            read_piece: MAX_PIECE + 1,
            ..AsyncIoOptions::default()
        },
        "read_piece",
        &(MAX_PIECE + 1).to_string(),
    );
    assert_invalid(
        AsyncIoOptions {
            send_piece: 0,
            ..AsyncIoOptions::default()
        },
        "send_piece",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            send_piece: MAX_PIECE + 1,
            ..AsyncIoOptions::default()
        },
        "send_piece",
        &(MAX_PIECE + 1).to_string(),
    );
    assert_invalid(
        AsyncIoOptions {
            write_piece: 0,
            ..AsyncIoOptions::default()
        },
        "write_piece",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            write_piece: MAX_PIECE + 1,
            ..AsyncIoOptions::default()
        },
        "write_piece",
        &(MAX_PIECE + 1).to_string(),
    );
    assert_invalid(
        AsyncIoOptions {
            attempts_per_poll: 0,
            ..AsyncIoOptions::default()
        },
        "attempts_per_poll",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            pieces_per_turn: 0,
            ..AsyncIoOptions::default()
        },
        "pieces_per_turn",
        "0",
    );
}

#[test]
fn rejects_invalid_ring_and_partition_options() {
    assert_invalid(
        AsyncIoOptions {
            partitions: Some(0),
            ..AsyncIoOptions::default()
        },
        "partitions",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            partitions: Some(DEFAULT_MAX_RINGS + 1),
            ..AsyncIoOptions::default()
        },
        "partitions",
        &(DEFAULT_MAX_RINGS + 1).to_string(),
    );
    assert_invalid(
        AsyncIoOptions {
            max_rings: 4,
            partitions: Some(5),
            ..AsyncIoOptions::default()
        },
        "partitions",
        "5",
    );

    for bad_entries in [0u32, 1, 3, MAX_RING_ENTRIES + 1, MAX_RING_ENTRIES * 2] {
        assert_invalid(
            AsyncIoOptions {
                ring_entries: bad_entries,
                ..AsyncIoOptions::default()
            },
            "ring_entries",
            &bad_entries.to_string(),
        );
    }

    assert_invalid(
        AsyncIoOptions {
            cq_multiplier: 0,
            ..AsyncIoOptions::default()
        },
        "cq_multiplier",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            cq_multiplier: MAX_CQ_MULTIPLIER + 1,
            ..AsyncIoOptions::default()
        },
        "cq_multiplier",
        &(MAX_CQ_MULTIPLIER + 1).to_string(),
    );

    assert_invalid(
        AsyncIoOptions {
            cancel_reserve_divisor: 1,
            ..AsyncIoOptions::default()
        },
        "cancel_reserve_divisor",
        "1",
    );
    let err = AsyncIo::open_with_options(AsyncIoOptions {
        ring_entries: 2,
        cq_multiplier: 1,
        cancel_reserve_divisor: 8,
        ioring_flush_entries: 2,
        ..AsyncIoOptions::default()
    })
    .expect_err("ring_entries=2, cq_multiplier=1 with cancel_reserve_divisor>0 must fail");
    assert_eq!(err.kind(), io::ErrorKind::InvalidInput);
    let msg = err.to_string();
    assert!(
        msg.contains("cancel_reserve_divisor")
            && msg.contains("ring_entries")
            && msg.contains("cq_multiplier")
            && msg.contains("8"),
        "error message {msg:?} must name cancel_reserve_divisor, ring_entries, cq_multiplier, and 8"
    );

    assert_invalid(
        AsyncIoOptions {
            max_rings: 0,
            ..AsyncIoOptions::default()
        },
        "max_rings",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            max_rings: MAX_MAX_RINGS + 1,
            ..AsyncIoOptions::default()
        },
        "max_rings",
        &(MAX_MAX_RINGS + 1).to_string(),
    );

    #[cfg(windows)]
    assert_invalid(
        AsyncIoOptions {
            max_rings: 257,
            ..AsyncIoOptions::default()
        },
        "max_rings",
        "257",
    );
}

#[test]
fn rejects_invalid_slab_and_pool_options() {
    assert_invalid(
        AsyncIoOptions {
            max_ops_per_slab: MIN_OPS_PER_SLAB - 1,
            ..AsyncIoOptions::default()
        },
        "max_ops_per_slab",
        &(MIN_OPS_PER_SLAB - 1).to_string(),
    );
    assert_invalid(
        AsyncIoOptions {
            max_ops_per_slab: MAX_OPS_PER_SLAB + 1,
            ..AsyncIoOptions::default()
        },
        "max_ops_per_slab",
        &(MAX_OPS_PER_SLAB + 1).to_string(),
    );

    for bad_chunk in [0u32, 3] {
        assert_invalid(
            AsyncIoOptions {
                slab_min_chunk: bad_chunk,
                ..AsyncIoOptions::default()
            },
            "slab_min_chunk",
            &bad_chunk.to_string(),
        );
        assert_invalid(
            AsyncIoOptions {
                slab_max_chunk: bad_chunk,
                ..AsyncIoOptions::default()
            },
            "slab_max_chunk",
            &bad_chunk.to_string(),
        );
    }

    assert_invalid(
        AsyncIoOptions {
            slab_min_chunk: DEFAULT_SLAB_MAX_CHUNK * 2,
            slab_max_chunk: DEFAULT_SLAB_MAX_CHUNK,
            ..AsyncIoOptions::default()
        },
        "slab_min_chunk",
        &(DEFAULT_SLAB_MAX_CHUNK * 2).to_string(),
    );
    assert_invalid(
        AsyncIoOptions {
            max_ops_per_slab: 64,
            slab_min_chunk: 64,
            slab_max_chunk: 128,
            ..AsyncIoOptions::default()
        },
        "slab_max_chunk",
        "128",
    );

    let over_queue = (MAX_QUEUE_SIZE as usize) + 1;
    assert_invalid(
        AsyncIoOptions {
            work_pool_chunk_size: 0,
            ..AsyncIoOptions::default()
        },
        "work_pool_chunk_size",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            work_pool_chunk_size: over_queue,
            ..AsyncIoOptions::default()
        },
        "work_pool_chunk_size",
        &over_queue.to_string(),
    );
    let over_pool = MAX_FRAME_POOL_CAPACITY + 1;
    assert_invalid(
        AsyncIoOptions {
            frame_pool_capacity: over_pool,
            ..AsyncIoOptions::default()
        },
        "frame_pool_capacity",
        &over_pool.to_string(),
    );
}

#[test]
fn rejects_invalid_timing_and_backend_batch_options() {
    assert_invalid(
        AsyncIoOptions {
            retry_backstop: Duration::ZERO,
            ..AsyncIoOptions::default()
        },
        "retry_backstop",
        &format!("{:?}", Duration::ZERO),
    );

    let one_us = Duration::from_micros(1);
    let ten_us = Duration::from_micros(10);
    let twenty_us = Duration::from_micros(20);
    assert_invalid(
        AsyncIoOptions {
            poll_pacing_base: Duration::ZERO,
            poll_pacing_max: one_us,
            ..AsyncIoOptions::default()
        },
        "poll_pacing_base",
        &format!("{one_us:?}"),
    );
    assert_invalid(
        AsyncIoOptions {
            poll_pacing_base: one_us,
            poll_pacing_max: Duration::ZERO,
            ..AsyncIoOptions::default()
        },
        "poll_pacing_max",
        &format!("{one_us:?}"),
    );
    assert_invalid(
        AsyncIoOptions {
            poll_pacing_base: twenty_us,
            poll_pacing_max: ten_us,
            ..AsyncIoOptions::default()
        },
        "poll_pacing_base",
        &format!("{twenty_us:?}"),
    );

    assert_invalid(
        AsyncIoOptions {
            iocp_batch: 0,
            ..AsyncIoOptions::default()
        },
        "iocp_batch",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            iocp_batch: MAX_IOCP_BATCH + 1,
            ..AsyncIoOptions::default()
        },
        "iocp_batch",
        &(MAX_IOCP_BATCH + 1).to_string(),
    );

    assert_invalid(
        AsyncIoOptions {
            ioring_flush_entries: 0,
            ..AsyncIoOptions::default()
        },
        "ioring_flush_entries",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            ioring_flush_entries: (DEFAULT_RING_ENTRIES as usize) + 1,
            ..AsyncIoOptions::default()
        },
        "ioring_flush_entries",
        &((DEFAULT_RING_ENTRIES as usize) + 1).to_string(),
    );
    assert_invalid(
        AsyncIoOptions {
            ring_entries: 8,
            ioring_flush_entries: 9,
            ..AsyncIoOptions::default()
        },
        "ioring_flush_entries",
        "9",
    );

    assert_invalid(
        AsyncIoOptions {
            epoll_events: 0,
            ..AsyncIoOptions::default()
        },
        "epoll_events",
        "0",
    );
    assert_invalid(
        AsyncIoOptions {
            epoll_events: MAX_EPOLL_EVENTS + 1,
            ..AsyncIoOptions::default()
        },
        "epoll_events",
        &(MAX_EPOLL_EVENTS + 1).to_string(),
    );

    let one_ms = Duration::from_millis(1);
    let two_ms = Duration::from_millis(2);
    assert_invalid(
        AsyncIoOptions {
            open_backoff_base: Duration::ZERO,
            open_backoff_max: one_us,
            ..AsyncIoOptions::default()
        },
        "open_backoff_base",
        &format!("{one_us:?}"),
    );
    assert_invalid(
        AsyncIoOptions {
            open_backoff_base: one_us,
            open_backoff_max: Duration::ZERO,
            ..AsyncIoOptions::default()
        },
        "open_backoff_max",
        &format!("{one_us:?}"),
    );
    assert_invalid(
        AsyncIoOptions {
            open_backoff_base: two_ms,
            open_backoff_max: one_ms,
            ..AsyncIoOptions::default()
        },
        "open_backoff_base",
        &format!("{two_ms:?}"),
    );
}

#[test]
fn accepts_valid_boundary_combinations_and_reflects_them_in_options() {
    let min_boundary = AsyncIoOptions {
        windows_ioring: false,
        positional_io: true,
        read_piece: 1,
        send_piece: 1,
        write_piece: 1,
        attempts_per_poll: 1,
        pieces_per_turn: 1,
        dead_letters: None,
        partitions: Some(1),
        ring_entries: 2,
        cq_multiplier: 1,
        cancel_reserve_divisor: 0,
        max_rings: 1,
        max_ops_per_slab: MIN_OPS_PER_SLAB,
        slab_min_chunk: 1,
        slab_max_chunk: MIN_OPS_PER_SLAB,
        work_pool_chunk_size: 1,
        frame_pool_capacity: 0,
        retry_backstop: Duration::from_nanos(1),
        poll_pacing_base: Duration::ZERO,
        poll_pacing_max: Duration::ZERO,
        iocp_batch: 1,
        ioring_flush_entries: 1,
        epoll_events: 1,
        open_backoff_base: Duration::ZERO,
        open_backoff_max: Duration::ZERO,
        clock: Clock::wall(),
    };
    let io = AsyncIo::open_with_options(min_boundary).expect("open with minimum valid bounds");
    let opts = io.options();
    assert!(!opts.windows_ioring);
    assert!(opts.positional_io);
    assert_eq!(opts.read_piece, 1);
    assert_eq!(opts.send_piece, 1);
    assert_eq!(opts.write_piece, 1);
    assert_eq!(opts.attempts_per_poll, 1);
    assert_eq!(opts.pieces_per_turn, 1);
    assert_eq!(opts.partitions, Some(1));
    assert_eq!(opts.ring_entries, 2);
    assert_eq!(opts.cq_multiplier, 1);
    assert_eq!(opts.cancel_reserve_divisor, 0);
    assert_eq!(opts.max_rings, 1);
    assert_eq!(opts.max_ops_per_slab, MIN_OPS_PER_SLAB);
    assert_eq!(opts.slab_min_chunk, 1);
    assert_eq!(opts.slab_max_chunk, MIN_OPS_PER_SLAB);
    assert_eq!(opts.work_pool_chunk_size, 1);
    assert_eq!(opts.frame_pool_capacity, 0);
    assert_eq!(opts.retry_backstop, Duration::from_nanos(1));
    assert_eq!(opts.poll_pacing_base, Duration::ZERO);
    assert_eq!(opts.poll_pacing_max, Duration::ZERO);
    assert_eq!(opts.iocp_batch, 1);
    assert_eq!(opts.ioring_flush_entries, 1);
    assert_eq!(opts.epoll_events, 1);
    assert_eq!(opts.open_backoff_base, Duration::ZERO);
    assert_eq!(opts.open_backoff_max, Duration::ZERO);

    let custom_pacing = AsyncIoOptions {
        partitions: Some(4),
        ring_entries: 16,
        cq_multiplier: 4,
        cancel_reserve_divisor: 2,
        max_rings: 4,
        max_ops_per_slab: 1024,
        slab_min_chunk: 64,
        slab_max_chunk: 1024,
        work_pool_chunk_size: 2048,
        frame_pool_capacity: 4096,
        retry_backstop: Duration::from_millis(50),
        poll_pacing_base: Duration::from_micros(5),
        poll_pacing_max: Duration::from_micros(50),
        iocp_batch: MAX_IOCP_BATCH,
        ioring_flush_entries: 16,
        epoll_events: MAX_EPOLL_EVENTS,
        open_backoff_base: Duration::from_micros(50),
        open_backoff_max: Duration::from_micros(50),
        clock: Clock::wall(),
        ..AsyncIoOptions::default()
    };
    let io = AsyncIo::open_with_options(custom_pacing).expect("open with custom valid options");
    let opts = io.options();
    assert_eq!(opts.partitions, Some(4));
    assert_eq!(opts.ring_entries, 16);
    assert_eq!(opts.cq_multiplier, 4);
    assert_eq!(opts.cancel_reserve_divisor, 2);
    assert_eq!(opts.max_rings, 4);
    assert_eq!(opts.max_ops_per_slab, 1024);
    assert_eq!(opts.slab_min_chunk, 64);
    assert_eq!(opts.slab_max_chunk, 1024);
    assert_eq!(opts.work_pool_chunk_size, 2048);
    assert_eq!(opts.frame_pool_capacity, 4096);
    assert_eq!(opts.retry_backstop, Duration::from_millis(50));
    assert_eq!(opts.poll_pacing_base, Duration::from_micros(5));
    assert_eq!(opts.poll_pacing_max, Duration::from_micros(50));
    assert_eq!(opts.iocp_batch, MAX_IOCP_BATCH);
    assert_eq!(opts.ioring_flush_entries, 16);
    assert_eq!(opts.epoll_events, MAX_EPOLL_EVENTS);
    assert_eq!(opts.open_backoff_base, Duration::from_micros(50));
    assert_eq!(opts.open_backoff_max, Duration::from_micros(50));

    let min_reserved = AsyncIo::open_with_options(AsyncIoOptions {
        ring_entries: 2,
        cq_multiplier: 2,
        cancel_reserve_divisor: 2,
        ioring_flush_entries: 2,
        ..AsyncIoOptions::default()
    })
    .expect("open with ring_entries=2, cq_multiplier=2, cancel_reserve_divisor=2");
    assert_eq!(min_reserved.options().ring_entries, 2);
    assert_eq!(min_reserved.options().cq_multiplier, 2);
    assert_eq!(min_reserved.options().cancel_reserve_divisor, 2);
}

#[cfg(any(target_os = "linux", target_os = "android"))]
mod linux_wiring {
    use std::io::Write;
    use std::os::fd::AsRawFd;
    use std::os::unix::net::UnixStream;
    use std::sync::Arc;
    use std::time::{Duration, Instant};

    use euhedral_core::frames::{Failure, Frame, FrameBox, FrameHeader};
    use euhedral_core::generics::{
        AbstractExecutor, LatticeReceiver, LatticeSource, LatticeTerminal, SourceCell,
    };
    use euhedral_core::impls::DefaultExecutor;
    use euhedral_data_structures::queues::{Consumer, MpscQueue, Multi, Producer, Single};
    use euhedral_io::{AsyncIo, AsyncIoOptions, IoBackend, IoBuf, OpOptions};

    struct DoneFrame;

    impl Frame for DoneFrame {}

    struct QueueReceiver {
        producer: Producer<FrameBox, Multi>,
        consumer: SourceCell<Consumer<FrameBox, Single>>,
    }

    impl QueueReceiver {
        fn new() -> Arc<Self> {
            let (_, queue_producer, queue_consumer) = MpscQueue::with_pool_and_handles(64, 2);
            Arc::new(Self {
                producer: queue_producer,
                consumer: SourceCell::new(queue_consumer),
            })
        }

        fn run_all(&self) -> usize {
            let mut consumer = self.consumer.try_enter().expect("single test drainer");
            let mut ran = 0;
            while let Some(frame) = consumer.poll() {
                DefaultExecutor::new().run(frame);
                ran += 1;
            }
            ran
        }
    }

    impl LatticeTerminal for QueueReceiver {
        fn add_upstream(&self, _upstream: Arc<dyn LatticeSource>) {}
    }

    impl LatticeReceiver for QueueReceiver {
        fn push(&self, frame: FrameBox) {
            self.producer.offer(frame).expect("unbounded queue");
        }

        fn on_complete(&self) {}

        fn on_error(&self, _error: Failure) {}
    }

    #[test]
    fn unpaced_readiness_polls_immediately_without_backoff() {
        for positional_io in [false, true] {
            // Unpaced: (0, 0) polls immediately on every request without waiting on a pacing window.
            let unpaced = AsyncIo::open_with_options(AsyncIoOptions {
                positional_io,
                poll_pacing_base: Duration::ZERO,
                poll_pacing_max: Duration::ZERO,
                ..AsyncIoOptions::default()
            })
            .expect("open unpaced AsyncIo");
            let rx = QueueReceiver::new();
            unpaced.clone().add_downstream(rx.clone());

            let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
            unpaced
                .recv_with(
                    ours.as_raw_fd(),
                    IoBuf {
                        bytes: vec![0; 8],
                        filled: 0,
                    },
                    OpOptions::default(),
                    Box::new(|done| {
                        assert_eq!(done.result.expect("recv ok"), 4);
                        FrameBox::new(FrameHeader::new(1), DoneFrame)
                    }),
                )
                .expect("submit recv");

            // Empty blind polls emit zero frames (no intermediate reap key frame).
            unpaced.request(1);
            assert_eq!(rx.run_all(), 0, "silent recv emits nothing");
            assert_eq!(unpaced.pending(), 1, "recv is still pending");
            unpaced.request(1);
            assert_eq!(rx.run_all(), 0, "still silent");

            // Once data arrives, unpaced readiness delivers immediately without waiting for backoff.
            theirs.write_all(b"ping").expect("write ping");
            let deadline = Instant::now() + Duration::from_secs(5);
            let mut delivered = 0;
            while delivered == 0 {
                assert!(Instant::now() < deadline, "recv did not complete");
                unpaced.request(1);
                delivered += rx.run_all();
            }
            assert_eq!(delivered, 1);
            assert_eq!(unpaced.pending(), 0);
        }
    }

    #[test]
    fn uring_and_positional_operate_with_minimum_and_custom_ring_options() {
        // Minimum ring_entries=2 with cq_multiplier=1 and cancel_reserve_divisor=0 (no extra reserve).
        let min_uring = AsyncIo::open_with_options(AsyncIoOptions {
            ring_entries: 2,
            cq_multiplier: 1,
            cancel_reserve_divisor: 0,
            max_rings: 257,
            max_ops_per_slab: 64,
            slab_min_chunk: 64,
            slab_max_chunk: 64,
            ioring_flush_entries: 2,
            ..AsyncIoOptions::default()
        })
        .expect("open with ring_entries=2, cq_multiplier=1, cancel_reserve_divisor=0");
        assert_eq!(min_uring.options().ring_entries, 2);
        assert_eq!(min_uring.options().cq_multiplier, 1);
        assert_eq!(min_uring.options().cancel_reserve_divisor, 0);
        assert_eq!(min_uring.options().max_rings, 257);

        let (ours, mut theirs) = UnixStream::pair().expect("socket pair");
        theirs.write_all(b"ping").expect("write ping");

        min_uring
            .recv(
                ours.as_raw_fd(),
                IoBuf {
                    bytes: vec![0; 8],
                    filled: 0,
                },
                Box::new(|done| {
                    assert_eq!(done.result.expect("recv ok"), 4);
                    assert_eq!(&done.buf.bytes[..done.buf.filled], b"ping");
                    FrameBox::new(FrameHeader::new(3), DoneFrame)
                }),
            )
            .expect("submit recv on min_uring");

        let deadline = Instant::now() + Duration::from_secs(5);
        let mut received = 0;
        while received == 0 {
            assert!(Instant::now() < deadline, "min_uring recv did not complete");
            min_uring.reap();
            min_uring.pull(&mut |_| received += 1, &mut |_| false, u64::MAX);
        }
        assert_eq!(min_uring.pending(), 0);

        // Minimum reserved ring: ring_entries=2, cq_multiplier=2, cancel_reserve_divisor=2.
        let min_reserved = AsyncIo::open_with_options(AsyncIoOptions {
            ring_entries: 2,
            cq_multiplier: 2,
            cancel_reserve_divisor: 2,
            ioring_flush_entries: 2,
            ..AsyncIoOptions::default()
        })
        .expect("open with ring_entries=2, cq_multiplier=2, cancel_reserve_divisor=2");
        theirs.write_all(b"rsv!").expect("write rsv!");
        min_reserved
            .recv(
                ours.as_raw_fd(),
                IoBuf {
                    bytes: vec![0; 8],
                    filled: 0,
                },
                Box::new(|done| {
                    assert_eq!(done.result.expect("recv ok"), 4);
                    assert_eq!(&done.buf.bytes[..done.buf.filled], b"rsv!");
                    FrameBox::new(FrameHeader::new(5), DoneFrame)
                }),
            )
            .expect("submit recv on min_reserved");
        let deadline = Instant::now() + Duration::from_secs(5);
        let mut received = 0;
        while received == 0 {
            assert!(
                Instant::now() < deadline,
                "min_reserved recv did not complete"
            );
            min_reserved.reap();
            min_reserved.pull(&mut |_| received += 1, &mut |_| false, u64::MAX);
        }
        assert_eq!(min_reserved.pending(), 0);

        // Positional backend honors custom epoll_events and completes I/O cleanly.
        let pos = AsyncIo::open_with_options(AsyncIoOptions {
            positional_io: true,
            epoll_events: 128,
            ..AsyncIoOptions::default()
        })
        .expect("open positional with custom epoll_events");
        assert_eq!(pos.backend(), IoBackend::Positional);
        assert_eq!(pos.options().epoll_events, 128);

        theirs.write_all(b"pong").expect("write pong");
        pos.recv(
            ours.as_raw_fd(),
            IoBuf {
                bytes: vec![0; 8],
                filled: 0,
            },
            Box::new(|done| {
                assert_eq!(done.result.expect("recv ok"), 4);
                assert_eq!(&done.buf.bytes[..done.buf.filled], b"pong");
                FrameBox::new(FrameHeader::new(4), DoneFrame)
            }),
        )
        .expect("submit recv on positional");

        let deadline = Instant::now() + Duration::from_secs(5);
        let mut received = 0;
        while received == 0 {
            assert!(
                Instant::now() < deadline,
                "positional recv did not complete"
            );
            pos.reap();
            pos.pull(&mut |_| received += 1, &mut |_| false, u64::MAX);
        }
        assert_eq!(pos.pending(), 0);
    }
}

#[test]
fn udp_bind_applies_broadcast_options_and_refuses_duplicate_default_bind() {
    use euhedral_io::UdpSocketOptions;
    use std::net::UdpSocket;

    let io = AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: true,
        windows_ioring: false,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    let address = "127.0.0.1:0".parse().unwrap();
    let (socket, _) = io
        .udp_socket_bind(address, UdpSocketOptions::default())
        .unwrap();
    let socket = UdpSocket::from(socket);
    assert!(!socket.broadcast().unwrap());
    let error = io
        .udp_socket_bind(socket.local_addr().unwrap(), UdpSocketOptions::default())
        .unwrap_err();
    assert_eq!(error.kind(), std::io::ErrorKind::AddrInUse);
    assert_eq!(io.pending(), 0);

    let (socket, _) = io
        .udp_socket_bind(
            address,
            UdpSocketOptions {
                broadcast: true,
                ..UdpSocketOptions::default()
            },
        )
        .unwrap();
    assert!(UdpSocket::from(socket).broadcast().unwrap());
}

#[cfg(any(target_os = "linux", target_os = "android"))]
#[test]
fn udp_bind_reuses_an_address_when_both_sockets_opt_in() {
    use euhedral_io::UdpSocketOptions;
    use std::net::UdpSocket;

    let io = AsyncIo::open_with_options(AsyncIoOptions {
        positional_io: true,
        ..AsyncIoOptions::default()
    })
    .unwrap();
    let options = UdpSocketOptions {
        reuse_addr: true,
        ..UdpSocketOptions::default()
    };
    let (first, _) = io
        .udp_socket_bind("127.0.0.1:0".parse().unwrap(), options)
        .unwrap();
    let first = UdpSocket::from(first);
    let address = first.local_addr().unwrap();
    let (second, _) = io.udp_socket_bind(address, options).unwrap();
    assert_eq!(UdpSocket::from(second).local_addr().unwrap(), address);
}
