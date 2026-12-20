use super::STATE;
use crate::atomics::thread_random::next_u64;

#[test]
fn the_random_stream_advances_the_calling_threads_state() {
    const FIRST_STATE: u64 = 0x9e37_79b9_7f4a_7c15;
    const SECOND_STATE: u64 = 0x3c6e_f372_fe94_f82a;
    STATE.with(|state| {
        let previous = state.replace(0);
        let first = next_u64();
        assert_eq!(state.get(), FIRST_STATE);
        let second = next_u64();
        assert_eq!(state.replace(previous), SECOND_STATE);
        assert_eq!(first, 0xe220_a839_7b1d_cdaf);
        assert_eq!(second, 0x6e78_9e6a_a1b9_65f4);
    });
}
