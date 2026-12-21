use super::*;
use crate::queues::queue_utils::MAX_SIZE;

#[test]
fn validate_capacity_exact_boundaries() {
    assert_eq!(
        validate_capacity(0),
        Err(PoolCapacityError { requested: 0 })
    );
    assert_eq!(validate_capacity(1), Ok(1));
    assert_eq!(validate_capacity(MAX_CAPACITY - 1), Ok(MAX_CAPACITY));
    assert_eq!(validate_capacity(MAX_CAPACITY), Ok(MAX_CAPACITY));
    assert_eq!(
        validate_capacity(MAX_CAPACITY + 1),
        Err(PoolCapacityError {
            requested: MAX_CAPACITY + 1,
        })
    );
    let max_ring = usize::try_from(MAX_SIZE).unwrap();
    assert_eq!(
        validate_capacity(max_ring - 1),
        Err(PoolCapacityError {
            requested: max_ring - 1,
        })
    );
    assert_eq!(
        validate_capacity(max_ring),
        Err(PoolCapacityError {
            requested: max_ring,
        })
    );
}
