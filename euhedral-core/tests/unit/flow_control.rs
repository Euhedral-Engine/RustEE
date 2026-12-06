use super::*;

#[test]
fn levels_rise_with_locality() {
    assert_eq!(RoutingPolicy::Anywhere.level(), 0);
    assert_eq!(RoutingPolicy::SocketLocal.level(), 1);
    assert_eq!(RoutingPolicy::CacheLocal.level(), 2);
    assert!(RoutingPolicy::Anywhere < RoutingPolicy::SocketLocal);
    assert!(RoutingPolicy::SocketLocal < RoutingPolicy::CacheLocal);
}

#[test]
fn defaults_to_anywhere() {
    assert_eq!(RoutingPolicy::default(), RoutingPolicy::Anywhere);
}
