//! A deliberate device fault under an ordered work pool where only the item behind the fault asks for a retirement: its
//! callback never comes, and the user's health check must find the fault and declare the device dead, which ends the
//! retirement. A sticky fault poisons the context for the whole process, so this file holds one test and runs as its
//! own process. Skips, passing, when no driver or device is present.
#![cfg(feature = "cuda")]

mod common;

#[test]
fn a_retirement_behind_a_faulted_lane_ends_once_the_health_check_declares_the_device_dead() {
    common::cuda_support::fault_run(false);
}
