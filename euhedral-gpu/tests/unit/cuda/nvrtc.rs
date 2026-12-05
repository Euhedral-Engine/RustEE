use super::*;

#[test]
fn the_unix_search_order_is_explicit_env_sonames_then_toolkits() {
    let env = |k: &str| match k {
        "CUDA_HOME" => Some(OsString::from("/x/cuda")),
        "CUDA_PATH" => Some(OsString::from("/y/cuda")),
        _ => None,
    };
    // The paths are Unix paths: where `join` makes a backslash, compare with slashes.
    let slashed = |p: &Path| p.to_str().unwrap().replace('\\', "/");
    let list = |dir: &Path| -> Vec<PathBuf> {
        let names: &[&str] = match slashed(dir).as_str() {
            "/x/cuda/lib64" => &[
                "libnvrtc.so.12",
                "libnvrtc-builtins.so.13.1",
                "libnvrtc.so.13",
                "libnvrtc.so",
            ],
            "/y/cuda/lib64" => &["libnvrtc.so.12"],
            "/usr/local" => &["cuda-12.4", "cuda-11.8", "src"],
            "/usr/local/cuda-12.4/lib64" => &["libnvrtc.so.12"],
            _ => &[],
        };
        names.iter().map(|n| dir.join(n)).collect()
    };
    let file = |p: &str| Candidate::File(PathBuf::from(p));
    let slash_all = |found: Vec<Candidate>| -> Vec<Candidate> {
        found
            .into_iter()
            .map(|c| match c {
                Candidate::File(p) => file(&slashed(&p)),
                other => other,
            })
            .collect()
    };
    let got = slash_all(candidates_unix(None, &env, &list));
    assert_eq!(
        got,
        [
            Candidate::Soname("libnvrtc.so.13"),
            Candidate::Soname("libnvrtc.so.12"),
            Candidate::Soname("libnvrtc.so"),
            file("/x/cuda/lib64/libnvrtc.so.13"),
            file("/x/cuda/lib64/libnvrtc.so.12"),
            file("/x/cuda/lib64/libnvrtc.so"),
            file("/y/cuda/lib64/libnvrtc.so.12"),
            file("/usr/local/cuda-12.4/lib64/libnvrtc.so.12"),
        ]
    );
    let with_env = |k: &str| match k {
        "EUHEDRAL_NVRTC" => Some(OsString::from("/opt/libnvrtc.so.13")),
        other => env(other),
    };
    assert_eq!(
        slash_all(candidates_unix(None, &with_env, &list))[0],
        file("/opt/libnvrtc.so.13"),
        "the environment comes first"
    );
    assert_eq!(
        slash_all(candidates_unix(
            Some(Path::new("/elsewhere/nvrtc.so")),
            &with_env,
            &list
        )),
        [file("/elsewhere/nvrtc.so")],
        "an explicit path is the only candidate"
    );
}

#[test]
fn the_windows_search_order_is_explicit_env_path_then_toolkit_bins() {
    let base = std::env::current_dir().unwrap();
    let home = base.join("home");
    let cuda_path = base.join("cuda_path");
    let on_path = base.join("on_path");
    let other = base.join("other");
    let path_var =
        std::env::join_paths([Path::new("relative"), other.as_path(), on_path.as_path()]).unwrap();
    let env = |k: &str| match k {
        "CUDA_HOME" => Some(home.clone().into_os_string()),
        "CUDA_PATH" => Some(cuda_path.clone().into_os_string()),
        "PATH" => Some(path_var.clone()),
        _ => None,
    };
    let home_x64 = home.join("bin").join("x64");
    let home_bin = home.join("bin");
    let list = |dir: &Path| -> Vec<PathBuf> {
        let names: &[&str] = if dir == on_path {
            &["Nvrtc64_130_0.dll", "nvrtc-builtins64_130.dll"]
        } else if dir == home_x64 {
            &[
                "nvrtc64_130_0.dll",
                "nvrtc-builtins64_130.dll",
                "cudart64_13.dll",
            ]
        } else if dir == home_bin {
            &[
                "nvrtc64_120_0.dll",
                "nvrtc64_112_0.dll",
                "nvrtc64_120_0.alt.dll",
            ]
        } else if dir == cuda_path.join("bin") {
            &["nvrtc64_120_0.dll"]
        } else if dir == Path::new("relative") {
            &["nvrtc64_130_0.dll"]
        } else {
            &[]
        };
        names.iter().map(|n| dir.join(n)).collect()
    };
    let file = |p: PathBuf| Candidate::File(p);
    assert_eq!(
        candidates_windows(None, &env, &list),
        [
            // PATH: found by name, absolute entries only (the relative one is never looked in).
            file(on_path.join("Nvrtc64_130_0.dll")),
            // CUDA_HOME before CUDA_PATH; `bin\x64` before `bin`; newest first.
            file(home_x64.join("nvrtc64_130_0.dll")),
            file(home_bin.join("nvrtc64_120_0.dll")),
            file(home_bin.join("nvrtc64_112_0.dll")),
            file(cuda_path.join("bin").join("nvrtc64_120_0.dll")),
        ]
    );
    let with_env = |k: &str| match k {
        "EUHEDRAL_NVRTC" => Some(OsString::from("nvrtc.dll")),
        other => env(other),
    };
    assert_eq!(
        candidates_windows(None, &with_env, &list)[0],
        file(PathBuf::from("nvrtc.dll")),
        "the environment comes first"
    );
    assert_eq!(
        candidates_windows(Some(Path::new("other.dll")), &with_env, &list),
        [file(PathBuf::from("other.dll"))],
        "an explicit path is the only candidate"
    );
}

#[test]
fn the_builtins_library_is_recognised_by_platform_name() {
    if cfg!(windows) {
        assert!(is_builtins("nvrtc-builtins64_130.dll"));
        assert!(!is_builtins("nvrtc64_130_0.dll"));
    } else {
        assert!(is_builtins("libnvrtc-builtins.so.13.1"));
        assert!(!is_builtins("libnvrtc.so.13"));
    }
}

#[test]
fn the_target_is_never_newer_than_the_device() {
    let supported = [75, 80, 86, 89, 90, 100, 120];
    assert_eq!(pick_target(&supported, 120), Some(Target::Cubin(120)));
    // A device NVRTC supports exactly gets machine code.
    assert_eq!(pick_target(&supported, 89), Some(Target::Cubin(89)));
    // A device between two supported architectures gets the older one's PTX, never a newer one.
    assert_eq!(pick_target(&supported, 87), Some(Target::Ptx(86)));
    assert_eq!(pick_target(&supported, 121), Some(Target::Ptx(120)));
    // A device older than everything NVRTC knows has no target.
    assert_eq!(pick_target(&supported, 61), None);
    assert_eq!(pick_target(&[], 120), None);
}

#[test]
fn the_arch_specific_target_is_the_exact_architecture_or_nothing() {
    let supported = [80, 90, 100, 120];
    let target = pick_arch_specific_target(&supported, 120).unwrap();
    assert_eq!(target, Target::CubinSpecific(120));
    assert_eq!(target.name(), "sm_120a");
    assert_ne!(target.name(), Target::Cubin(120).name());
    assert_eq!(target.extension(), "cubin");
    // Not listed: an error, never the generic target, an older architecture or PTX.
    assert_eq!(pick_arch_specific_target(&supported, 121), None);
    assert_eq!(pick_arch_specific_target(&supported, 89), None);
    // No `a` variant below sm_90, even when NVRTC lists the architecture.
    assert_eq!(pick_arch_specific_target(&[80, 89, 90], 89), None);
    assert_eq!(
        pick_arch_specific_target(&[80, 89, 90], 90),
        Some(Target::CubinSpecific(90))
    );
    assert_eq!(pick_arch_specific_target(&[], 120), None);
}
