use super::*;

#[test]
fn matches_the_fitted_model_on_reference_points() {
    // Logits of the upstream model.
    for (rank, productive, workers, body, contention, logit) in [
        (2, 1, 8, 100.0, 0.9, -1.7605688814085094),
        (8, 2, 16, 50.0, 0.95, 1.737208711759987),
        (3, 0, 4, 10_000.0, 0.1, -0.13891365758698182),
        (12, 4, 16, 200.0, 0.5, -2.1275043587734475),
        (8, 2, 16, 50.0, 0.05, -4.09420382484942),
    ] {
        let actual = score(rank, productive, workers, body, contention);
        assert!(
            (actual - logit).abs() < 1e-12,
            "{rank} {productive} {workers} {body} {contention}: {actual} vs {logit}"
        );
    }
}

#[test]
fn idles_at_or_above_the_threshold_logit() {
    assert!(should_idle(8, 2, 16, 50.0, 0.95));
    assert!(should_idle(3, 0, 4, 10_000.0, 0.1));
    assert!(!should_idle(2, 1, 8, 100.0, 0.9));
    assert!(!should_idle(8, 2, 16, 50.0, 0.05));
}
