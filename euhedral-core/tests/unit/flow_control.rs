use super::*;

#[test]
fn policies_order_by_locality() {
    assert!(RoutingPolicy::Anywhere < RoutingPolicy::SocketLocal);
    assert!(RoutingPolicy::SocketLocal < RoutingPolicy::CacheLocal);
}

#[test]
fn defaults_to_anywhere() {
    assert_eq!(RoutingPolicy::default(), RoutingPolicy::Anywhere);
}
