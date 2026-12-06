use super::*;

#[test]
fn captures_applies_and_restores_on_a_scratch_thread() {
    std::thread::spawn(|| {
        let affinity = LinuxAffinity::new(1);
        let original = affinity
            .capture_affinity()
            .expect("a thread always has an affinity mask");
        let cpus = CpuSet::from_words(&original);
        let first = cpus.first().unwrap();
        assert!(affinity.apply_exact(CpuSet::range(first, first + 1).words()));
        assert_eq!(
            affinity.capture_affinity(),
            Some(CpuSet::range(first, first + 1).words().to_vec())
        );
        assert_eq!(affinity.current_cpu(), Some(first));
        assert!(affinity.restore_exact(&original));
        assert_eq!(affinity.capture_affinity(), Some(original));
        assert!(affinity.set_timer_resolution(50_000));
    })
    .join()
    .unwrap();
}

#[test]
fn long_conversion_places_every_bit() {
    let longs = LinuxAffinity::to_longs(&[1, 1 << 63, 1]);
    let bits: Vec<usize> = longs
        .iter()
        .enumerate()
        .flat_map(|(i, &long)| {
            (0..LONG_BITS)
                .filter(move |b| long & (1 << b) != 0)
                .map(move |b| i * LONG_BITS + b)
        })
        .collect();
    assert_eq!(bits, [0, 127, 128]);
}
