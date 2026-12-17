//! Finding and opening a codec's system library at run time.
//!
//! Thread safety: free functions over value types.

use std::path::Path;

use euhedral_memory::loader::{self, Library};

use crate::error::MediaError;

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
    let names = loader::search_candidates(explicit, std::env::var_os(env_var), name)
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
