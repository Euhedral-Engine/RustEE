use super::*;

#[test]
fn route_state_discriminants_round_trip() {
    assert_eq!(RouteState::from_bits(0), None);
    for state in [RouteState::Joining, RouteState::Joined, RouteState::Ring] {
        assert_eq!(RouteState::from_bits(state as u64), Some(state));
    }
    assert_eq!(RouteState::from_bits(4), None);
}

#[test]
fn a_handle_has_the_state_that_claimed_it_until_it_is_cleared() {
    let set = HandleStates::default();
    assert_eq!(set.get(40), None);
    let Claim::Won(token) = set.claim(40, RouteState::Joining) else {
        panic!("first claim wins");
    };
    assert_eq!(
        set.claim(40, RouteState::Ring),
        Claim::Held(RouteState::Joining)
    );
    assert_eq!(set.get(40), Some(RouteState::Joining));
    assert_eq!(set.get(44), None);
    assert!(!set.advance(40, token, RouteState::Ring, RouteState::Joined));
    assert!(set.advance(40, token, RouteState::Joining, RouteState::Joined));
    assert!(!set.clear_token(40, token, RouteState::Joining));
    assert_eq!(set.get(40), Some(RouteState::Joined));
    set.clear(40);
    assert_eq!(set.get(40), None);
    assert!(
        matches!(set.claim(40, RouteState::Ring), Claim::Won(_)),
        "a reused handle value is claimed again"
    );
    assert!(set.clear_if(40, RouteState::Ring));
    assert_eq!(set.get(40), None);
}

#[test]
fn a_stale_token_never_advances_or_clears_a_later_claim_and_clear_leaves_joining_intact() {
    let set = HandleStates::default();
    let Claim::Won(first) = set.claim(40, RouteState::Joining) else {
        panic!("first claim wins");
    };
    // `clear` (forget) does not wipe an active `Joining` claim.
    set.clear(40);
    assert_eq!(set.get(40), Some(RouteState::Joining));
    // Only the claim's own token clears it.
    assert!(set.clear_token(40, first, RouteState::Joining));
    assert_eq!(set.get(40), None);
    // A second claim gets a distinct token.
    let Claim::Won(second) = set.claim(40, RouteState::Joining) else {
        panic!("second claim wins");
    };
    assert_ne!(first, second);
    // The first claim's stale token cannot advance or clear the second claim.
    assert!(!set.advance(40, first, RouteState::Joining, RouteState::Joined));
    assert!(!set.clear_token(40, first, RouteState::Joining));
    assert_eq!(set.get(40), Some(RouteState::Joining));
    // The second claim's own token advances cleanly, and `clear` then clears `Joined`.
    assert!(set.advance(40, second, RouteState::Joining, RouteState::Joined));
    assert_eq!(set.get(40), Some(RouteState::Joined));
    set.clear(40);
    assert_eq!(set.get(40), None);
}

#[test]
fn many_handles_spill_into_larger_levels_and_are_all_found() {
    let set = HandleStates::default();
    let count = if cfg!(miri) { 300 } else { 5000 };
    for handle in 0..count {
        assert!(matches!(
            set.claim(handle * 4, RouteState::Joined),
            Claim::Won(_)
        ));
    }
    for handle in 0..count {
        assert_eq!(set.get(handle * 4), Some(RouteState::Joined), "{handle}");
        assert_eq!(set.get(handle * 4 + 1), None);
    }
    for handle in (0..count).step_by(2) {
        set.clear(handle * 4);
    }
    for handle in 0..count {
        assert_eq!(set.get(handle * 4).is_some(), handle % 2 == 1, "{handle}");
    }
}

#[test]
fn a_value_that_does_not_fit_never_has_a_state() {
    let set = HandleStates::default();
    assert_eq!(set.claim(usize::MAX, RouteState::Joined), Claim::Full);
    assert_eq!(set.get(usize::MAX), None);
    set.clear(usize::MAX);
}

#[test]
fn threads_claiming_disjoint_handles_lose_none() {
    let set = HandleStates::default();
    let per = if cfg!(miri) { 40 } else { 2000 };
    std::thread::scope(|scope| {
        for thread in 0..4usize {
            let set = &set;
            scope.spawn(move || {
                for i in 0..per {
                    let handle = (i * 4 + thread) * 4;
                    assert!(matches!(
                        set.claim(handle, RouteState::Joined),
                        Claim::Won(_)
                    ));
                    assert_eq!(set.get(handle), Some(RouteState::Joined));
                    if i % 3 == 0 {
                        set.clear(handle);
                        assert_eq!(set.get(handle), None);
                    }
                }
            });
        }
    });
    for thread in 0..4usize {
        for i in 0..per {
            assert_eq!(
                set.get((i * 4 + thread) * 4).is_some(),
                i % 3 != 0,
                "{thread} {i}"
            );
        }
    }
}

#[test]
fn of_threads_claiming_one_handle_exactly_one_wins_each_round() {
    let rounds = if cfg!(miri) { 20 } else { 500 };
    for round in 0..rounds {
        let set = HandleStates::default();
        // Other handles around it, some cleared, so that its probe window is not clean.
        for other in 0..20 {
            set.claim(other * 4, RouteState::Joined);
            if other % 2 == 0 {
                set.clear(other * 4);
            }
        }
        let handle = 4 * (round % 20);
        let won: usize = std::thread::scope(|scope| {
            let workers: Vec<_> = (0..4)
                .map(|thread| {
                    let set = &set;
                    scope.spawn(move || {
                        let state = if thread % 2 == 0 {
                            RouteState::Joining
                        } else {
                            RouteState::Ring
                        };
                        usize::from(matches!(set.claim(handle, state), Claim::Won(_)))
                    })
                })
                .collect();
            workers.into_iter().map(|w| w.join().unwrap()).sum()
        });
        let was_held = round % 20 % 2 == 1;
        assert_eq!(won, usize::from(!was_held), "round {round}");
    }
}
