//! Finding and opening a codec's system library at run time.
//!
//! Thread safety: free functions over value types.

use std::path::Path;

use euhedral_memory::loader::{self, Library};

use crate::error::MediaError;

/// The environment variable that makes a test run (or any deployment) insist on the libraries it names: set to `1`, a
/// library path from the environment variable is the only candidate, so the host's own copy cannot stand in for it.
const REQUIRED_VAR: &str = "EUHEDRAL_AUDIO_REQUIRED";

/// The names to try: the loader's search, without the default name when `required` and the environment names a path.
fn candidate_names(
    explicit: Option<&Path>,
    env_value: Option<std::ffi::OsString>,
    name: &str,
    required: bool,
) -> Result<Vec<String>, String> {
    let named = env_value.as_ref().is_some_and(|v| !v.is_empty());
    let mut names = loader::search_candidates(explicit, env_value, name)?;
    if required && explicit.is_none() && named {
        names.pop();
    }
    Ok(names)
}

/// Opens the codec's library: `explicit` when given, otherwise the path in the environment variable `env_var`, then
/// the default `name` for the platform's loader.
///
/// # Errors
///
/// Returns [`MediaError::InvalidConfig`] for a path that is not UTF-8 and [`MediaError::Unsupported`] naming `name`
/// and every candidate's failure when none loads.
pub(crate) fn open(
    explicit: Option<&Path>,
    env_var: &str,
    name: &str,
    codec: &str,
) -> Result<Library, MediaError> {
    let required = std::env::var_os(REQUIRED_VAR).is_some_and(|v| v == "1");
    let names = candidate_names(explicit, std::env::var_os(env_var), name, required)
        .map_err(MediaError::InvalidConfig)?;
    #[allow(unsafe_code, reason = "loading a system library by name")]
    // SAFETY: the candidates are the platform's system library name, or paths the application chose.
    unsafe { loader::open_first(&names) }.map_err(|failures| {
        MediaError::Unsupported(format!(
            "{codec} decoding needs the library {name}, which did not load ({failures})"
        ))
    })
}

#[cfg(test)]
#[path = "../tests/unit/codec_lib.rs"]
mod tests;
