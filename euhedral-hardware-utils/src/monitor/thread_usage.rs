//! A thread's CPU time and involuntary context switches, to tell OS preemption from slow code.

/// The calling thread's CPU time and involuntary context switches so far: a callback that ran over
/// its budget but used less CPU than that, with the scheduler having taken the CPU away, was
/// preempted (the OS), not slow (its code).
///
/// Measured on Linux and Android; elsewhere [`ThreadUsage::now`] returns the default (zero, with
/// `on_cpu` unknown). A plain value; `now` reads the calling thread only, so it is safe to call from any thread.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ThreadUsage {
    pub cpu_ns: u64,
    pub involuntary_switches: u64,
    /// The CPU the thread is on now (`u32::MAX` if unknown).
    pub on_cpu: u32,
}

/// `getrusage`'s calling-thread target (Linux's 1; the libc crate does not name it for Android).
#[cfg(target_os = "linux")]
const RUSAGE_THREAD: libc::c_int = libc::RUSAGE_THREAD;
#[cfg(target_os = "android")]
const RUSAGE_THREAD: libc::c_int = 1;

impl ThreadUsage {
    /// Now, for the calling thread (two cheap system calls; zero where they fail).
    #[cfg(any(target_os = "linux", target_os = "android"))]
    #[allow(unsafe_code, reason = "clock_gettime and getrusage with out pointers")]
    #[inline]
    pub fn now() -> Self {
        let mut ts = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: an out pointer to a timespec, valid for the call.
        let cpu = unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut ts) };
        // SAFETY: an all-zero rusage is a valid value to be overwritten.
        let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
        // SAFETY: an out pointer to an rusage; RUSAGE_THREAD is the calling thread.
        let ru = unsafe { libc::getrusage(RUSAGE_THREAD, &mut usage) };
        // SAFETY: no arguments; it only reads the calling thread's CPU.
        let on_cpu = unsafe { libc::sched_getcpu() };
        Self {
            cpu_ns: if cpu == 0 {
                (ts.tv_sec as u64).saturating_mul(1_000_000_000) + ts.tv_nsec as u64
            } else {
                0
            },
            involuntary_switches: if ru == 0 { usage.ru_nivcsw as u64 } else { 0 },
            on_cpu: u32::try_from(on_cpu).unwrap_or(u32::MAX),
        }
    }

    /// Not measured on this platform: the default, with the CPU unknown.
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    #[inline]
    pub fn now() -> Self {
        Self {
            on_cpu: u32::MAX,
            ..Self::default()
        }
    }
}
