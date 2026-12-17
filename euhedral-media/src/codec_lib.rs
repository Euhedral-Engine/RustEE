//! Finding and opening a codec's system library at run time.
//!
//! Thread safety: free functions over value types.

use std::ffi::OsString;
use std::path::Path;

use euhedral_memory::loader::Library;

use crate::error::MediaError;

/// The library names to try, in order: only `explicit` when given, otherwise the path in the environment variable
/// (when set and non-empty), then the default `name` for the platform's loader.
pub(crate) fn candidates(
    explicit: Option<&Path>,
    env_value: Option<OsString>,
    name: &str,
) -> Result<Vec<String>, MediaError> {
    let text = |path: &Path| {
        path.to_str().map(str::to_owned).ok_or_else(|| {
            MediaError::InvalidConfig(format!("library path is not valid UTF-8: {path:?}"))
        })
    };
    if let Some(path) = explicit {
        return Ok(vec![text(path)?]);
    }
    let mut out = Vec::with_capacity(2);
    if let Some(value) = env_value.filter(|v| !v.is_empty()) {
        out.push(text(Path::new(&value))?);
    }
    out.push(name.to_owned());
    Ok(out)
}

/// Opens the first candidate that loads, reading `env_var` from the environment.
///
/// # Errors
///
/// Returns [`MediaError::Unsupported`] naming `name` and every candidate's failure when none loads.
pub(crate) fn open(
    explicit: Option<&Path>,
    env_var: &str,
    name: &str,
    codec: &str,
) -> Result<Library, MediaError> {
    let names = candidates(explicit, std::env::var_os(env_var), name)?;
    let mut failures = Vec::with_capacity(names.len());
    for candidate in &names {
        #[allow(unsafe_code, reason = "loading a system library by name")]
        // SAFETY: the candidate is the platform's system library name, or a path the application chose.
        match unsafe { Library::open(candidate) } {
            Ok(library) => return Ok(library),
            Err(reason) => failures.push(reason),
        }
    }
    Err(MediaError::Unsupported(format!(
        "{codec} decoding needs the library {name}, which did not load ({})",
        failures.join("; ")
    )))
}

#[cfg(test)]
#[path = "../tests/unit/codec_lib.rs"]
mod tests;
