//! Bounded reads of small kernel files, with a memory of which sources have been seen.

use crate::monitor::sampling::{Signal, SignalValue};
use std::collections::HashSet;
use std::fmt;
use std::fs::File;
use std::io::{self, Read as _};
use std::path::{Path, PathBuf};

/// Kernel text files are far smaller; a larger file is treated as unreadable rather than parsed in
/// part.
pub(crate) const MAX_FILE_BYTES: u64 = 1 << 20;

/// Reads at most [`MAX_FILE_BYTES`]; a larger file is an error.
pub(crate) fn read_bounded(path: &Path) -> io::Result<String> {
    let mut text = String::new();
    File::open(path)?
        .take(MAX_FILE_BYTES + 1)
        .read_to_string(&mut text)?;
    if text.len() as u64 > MAX_FILE_BYTES {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "file exceeds the read bound",
        ));
    }
    Ok(text)
}

/// A bounded read, trimmed, or `None`.
pub(crate) fn read_trimmed(path: &Path) -> Option<String> {
    read_bounded(path).ok().map(|text| text.trim().to_owned())
}

/// The outcome of reading one source.
#[derive(Debug)]
pub(crate) enum Read {
    Text(String),
    /// The host does not provide it or denies access to it.
    Absent,
    /// It exists, or existed, but could not be read.
    Failed,
}

/// An optional kernel source that Android may deny for the lifetime of a monitor.
#[derive(Debug, Default)]
pub(crate) struct OptionalSource {
    path: PathBuf,
    skip_on_denial: bool,
    denied: bool,
}

impl OptionalSource {
    pub(crate) fn new(path: PathBuf) -> Self {
        Self {
            path,
            skip_on_denial: cfg!(target_os = "android"),
            denied: false,
        }
    }

    pub(crate) fn read<T>(
        &mut self,
        read: impl FnOnce(&Path) -> io::Result<T>,
    ) -> Option<io::Result<T>> {
        if self.denied {
            return None;
        }
        let result = read(&self.path);
        if self.skip_on_denial
            && result
                .as_ref()
                .is_err_and(|error| error.kind() == io::ErrorKind::PermissionDenied)
        {
            self.denied = true;
            return None;
        }
        Some(result)
    }
}

/// Reads sources and remembers which were ever read, so one that vanishes is a failure rather than
/// a missing feature.
pub(crate) struct Sources {
    seen: HashSet<PathBuf>,
    reader: fn(&Path) -> io::Result<String>,
}

impl fmt::Debug for Sources {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Sources")
            .field("seen", &self.seen)
            .finish_non_exhaustive()
    }
}

impl Default for Sources {
    fn default() -> Self {
        Self::with_reader(read_bounded)
    }
}

impl Sources {
    pub(crate) fn with_reader(reader: fn(&Path) -> io::Result<String>) -> Self {
        Self {
            seen: HashSet::new(),
            reader,
        }
    }

    pub(crate) fn read(&mut self, path: Option<&Path>) -> Read {
        let Some(path) = path else {
            return Read::Absent;
        };
        self.classify(path, (self.reader)(path))
    }

    pub(crate) fn read_optional(&mut self, source: &mut OptionalSource) -> Read {
        match source.read(self.reader) {
            Some(result) => self.classify(&source.path, result),
            None => Read::Absent,
        }
    }

    fn classify(&mut self, path: &Path, result: io::Result<String>) -> Read {
        match result {
            Ok(text) => {
                if !self.seen.contains(path) {
                    self.seen.insert(path.to_path_buf());
                }
                Read::Text(text)
            }
            Err(error)
                if matches!(
                    error.kind(),
                    io::ErrorKind::NotFound
                        | io::ErrorKind::PermissionDenied
                        | io::ErrorKind::Unsupported
                ) && !self.seen.contains(path) =>
            {
                Read::Absent
            }
            Err(error) => {
                log::debug!("cannot read {}: {error}", path.display());
                Read::Failed
            }
        }
    }

    /// Reads and parses a source into a signal: absent is unsupported; unreadable or unparsable is a
    /// transient failure.
    pub(crate) fn signal<T: SignalValue>(
        &mut self,
        path: Option<&Path>,
        at: i64,
        parse: impl FnOnce(&str) -> Option<T>,
    ) -> Signal<T> {
        signal_of(&self.read(path), at, parse)
    }
}

/// The signal for an already-read source.
pub(crate) fn signal_of<T: SignalValue>(
    read: &Read,
    at: i64,
    parse: impl FnOnce(&str) -> Option<T>,
) -> Signal<T> {
    match read {
        Read::Text(text) => parse(text).map_or_else(
            || Signal::transient_failure(at),
            |value| Signal::valid(value, at),
        ),
        Read::Absent => Signal::unsupported(at),
        Read::Failed => Signal::transient_failure(at),
    }
}

#[cfg(test)]
#[path = "../../../tests/unit/platform/linux/fs.rs"]
mod tests;
