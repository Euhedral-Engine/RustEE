use super::*;

/// A fresh directory in the build's target directory (never the system's temporary directory).
#[allow(clippy::disallowed_methods, reason = "a test fixture")]
fn scratch(name: &str) -> PathBuf {
    let dir = crate::test_scratch::test_scratch_dir(|| {
        let exe = std::env::current_exe().unwrap();
        exe.parent().unwrap().join("module-cache-tests")
    })
    .join(format!("{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

/// Everything a key covers, to edit one input at a time.
#[derive(Clone)]
struct Inputs {
    options: CompileOptions,
    source: String,
    target: String,
    version: (i32, i32),
    build: String,
}

fn inputs() -> Inputs {
    Inputs {
        options: CompileOptions {
            options: vec!["--std=c++17".into(), "-O3".into()],
            headers: vec![("a.h".into(), "#define A 1".into())],
            include_paths: vec![PathBuf::from("/inc")],
            ..CompileOptions::default()
        },
        source: "kernel".into(),
        target: "sm_120".into(),
        version: (13, 1),
        build: "libnvrtc.so.13.1.80:1000:1".into(),
    }
}

fn key(i: &Inputs) -> CacheKey {
    cache_key(&KeyMaterial {
        source: &i.source,
        options: &i.options,
        target: &i.target,
        compiler_version: i.version,
        compiler_build: &i.build,
    })
}

#[test]
fn the_key_changes_with_each_input() {
    let base = key(&inputs());
    assert_eq!(base, key(&inputs()));
    let edits: [fn(&mut Inputs); 9] = [
        |i| i.source.push(' '),
        |i| i.options.options[0] = "--std=c++20".into(),
        |i| i.options.options.reverse(),
        |i| i.options.headers[0].1 = "#define A 2".into(),
        |i| i.options.headers[0].0 = "b.h".into(),
        |i| i.options.include_paths[0] = PathBuf::from("/other"),
        |i| i.target = "sm_90".into(),
        |i| i.version = (13, 2),
        |i| i.build = "libnvrtc.so.13.1.115:1000:1".into(),
    ];
    for (n, edit) in edits.iter().enumerate() {
        let mut edited = inputs();
        edit(&mut edited);
        assert_ne!(key(&edited), base, "edit {n}");
    }
}

#[test]
fn the_arch_specific_target_has_its_own_key() {
    let generic = Inputs {
        target: "sm_120".into(),
        ..inputs()
    };
    let specific = Inputs {
        target: "sm_120a".into(),
        ..inputs()
    };
    assert_ne!(key(&generic), key(&specific));
}

#[test]
#[allow(clippy::disallowed_methods, reason = "a test fixture")]
fn stores_are_atomic_renames() {
    let dir = scratch("atomic");
    let cache = ModuleCache::new(&dir);
    let k = CacheKey(1, 2);
    cache.store(k, "cubin", b"first").unwrap();
    let names = |dir: &PathBuf| -> Vec<String> {
        std::fs::read_dir(dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
            .collect()
    };
    assert_eq!(names(&dir), [format!("{:016x}{:016x}.cubin", 1, 2)]);
    assert_eq!(cache.load(k, "cubin").as_deref(), Some(&b"first"[..]));
    cache.store(k, "cubin", b"second, longer").unwrap();
    assert_eq!(
        cache.load(k, "cubin").as_deref(),
        Some(&b"second, longer"[..])
    );
    assert_eq!(names(&dir).len(), 1, "no temporary file is left");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_missing_entry_loads_as_none() {
    let cache = ModuleCache::new(scratch("missing"));
    assert_eq!(cache.load(CacheKey(3, 4), "ptx"), None);
}
