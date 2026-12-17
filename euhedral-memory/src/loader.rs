//! The dynamic loader behind the runtime-loaded libraries: open a library by name, look up a symbol, find the file a
//! loaded address came from, and search for a library by an explicit path, an environment variable and a default name.
//! `dlopen`, `dlsym` and `dladdr` on Unix; `LoadLibraryExW`, `GetProcAddress` and `GetModuleHandleExW` with
//! `GetModuleFileNameW` on Windows. Every runtime-loaded library uses this one type, so the two platforms differ only
//! here.
//!
//! Thread safety: [`Library`] is `Send + Sync`; the free functions hold no state.

use std::ffi::{CStr, OsString, c_void};
use std::path::{Path, PathBuf};

/// The library names to try, in order: only `explicit` when given, otherwise the path in `env_value` (when set and
/// non-empty), then the platform loader's `default_name`.
///
/// # Errors
///
/// Returns a message when a path is not valid UTF-8.
pub fn search_candidates(
    explicit: Option<&Path>,
    env_value: Option<OsString>,
    default_name: &str,
) -> Result<Vec<String>, String> {
    let text = |path: &Path| {
        path.to_str()
            .map(str::to_owned)
            .ok_or_else(|| format!("library path is not valid UTF-8: {path:?}"))
    };
    if let Some(path) = explicit {
        return Ok(vec![text(path)?]);
    }
    let mut out = Vec::with_capacity(2);
    if let Some(value) = env_value.filter(|v| !v.is_empty()) {
        out.push(text(Path::new(&value))?);
    }
    out.push(default_name.to_owned());
    Ok(out)
}

/// Opens the first of `candidates` that loads. The error is every candidate's failure, joined with `"; "`.
///
/// # Safety
/// As [`Library::open`], for every candidate.
pub unsafe fn open_first(candidates: &[String]) -> Result<Library, String> {
    let mut failures = Vec::with_capacity(candidates.len());
    for candidate in candidates {
        // SAFETY: the caller's contract covers every candidate.
        match unsafe { Library::open(candidate) } {
            Ok(library) => return Ok(library),
            Err(reason) => failures.push(reason),
        }
    }
    Err(failures.join("; "))
}

/// A library the loader opened. It is never closed: a driver or a compiler stays for the process, and the symbols
/// looked up in it stay valid.
#[derive(Clone, Copy, Debug)]
pub struct Library {
    /// The loader's handle, kept as an integer so a `Library` is `Send + Sync`.
    handle: usize,
}

impl Library {
    /// Opens the library `name`. On Unix a name goes to the dynamic linker as it is. On Windows a bare name (no
    /// separator) is a system library, looked for in the system directory only (never the working directory, the
    /// application directory or `PATH`, where a planted file would win); an absolute path is loaded from there, with
    /// the libraries it depends on looked for beside it first; any other path is an error. The error names the
    /// library and carries the loader's reason, e.g. `"nvcuda.dll: ..."`.
    ///
    /// # Safety
    /// Loading a library runs its initialisers in this process. The caller trusts the file `name` resolves to: a
    /// system library, or a path the caller chose.
    pub unsafe fn open(name: &str) -> Result<Library, String> {
        imp::open(name)
            .map(|handle| Library { handle })
            .map_err(|reason| format!("{name}: {reason}"))
    }

    /// The address of the exported `name`, or null when the library has no such symbol.
    pub fn symbol(&self, name: &CStr) -> *mut c_void {
        imp::symbol(self.handle, name)
    }

    /// Like [`symbol`](Self::symbol), but a missing symbol is the error `"no <name>"`.
    pub fn require(&self, name: &CStr) -> Result<*mut c_void, String> {
        let p = self.symbol(name);
        if p.is_null() {
            Err(format!("no {}", name.to_string_lossy()))
        } else {
            Ok(p)
        }
    }

    /// The file the loader mapped the code at `address` from, when it says. The library's own directory is its
    /// parent.
    pub fn file_of(address: *mut c_void) -> Option<PathBuf> {
        imp::file_of(address)
    }
}

#[cfg(unix)]
mod imp {
    use std::ffi::{CStr, CString, c_void};
    use std::path::PathBuf;

    pub(super) fn open(name: &str) -> Result<usize, String> {
        let c = CString::new(name).map_err(|_| "the name contains a NUL".to_owned())?;
        // SAFETY: a NUL-terminated name; the handle is never closed.
        let lib = unsafe { libc::dlopen(c.as_ptr(), libc::RTLD_NOW | libc::RTLD_GLOBAL) };
        if lib.is_null() {
            // SAFETY: `dlerror` returns a NUL-terminated string owned by the loader, or null.
            let p = unsafe { libc::dlerror() };
            Err(if p.is_null() {
                "unknown error".into()
            } else {
                // SAFETY: as above; copied before the next loader call.
                unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned()
            })
        } else {
            Ok(lib as usize)
        }
    }

    pub(super) fn symbol(handle: usize, name: &CStr) -> *mut c_void {
        // SAFETY: a handle `open` returned (never closed) and a NUL-terminated name.
        unsafe { libc::dlsym(handle as *mut c_void, name.as_ptr()) }
    }

    pub(super) fn file_of(address: *mut c_void) -> Option<PathBuf> {
        let mut info: libc::Dl_info = libc::Dl_info {
            dli_fname: std::ptr::null(),
            dli_fbase: std::ptr::null_mut(),
            dli_sname: std::ptr::null(),
            dli_saddr: std::ptr::null_mut(),
        };
        // SAFETY: an address inside a loaded library and an out pointer to a zeroed `Dl_info`.
        if unsafe { libc::dladdr(address, &mut info) } == 0 || info.dli_fname.is_null() {
            return None;
        }
        // SAFETY: `dli_fname` is a NUL-terminated path owned by the loader.
        let name = unsafe { CStr::from_ptr(info.dli_fname) };
        Some(PathBuf::from(name.to_string_lossy().into_owned()))
    }
}

#[cfg(windows)]
mod imp {
    use std::ffi::{CStr, OsString, c_void};
    use std::os::windows::ffi::{OsStrExt, OsStringExt};
    use std::path::{Path, PathBuf};

    use windows_sys::Win32::Foundation::{HMODULE, MAX_PATH};
    use windows_sys::Win32::System::LibraryLoader::{
        GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS, GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
        GetModuleFileNameW, GetModuleHandleExW, GetProcAddress, LOAD_LIBRARY_SEARCH_SYSTEM32,
        LOAD_WITH_ALTERED_SEARCH_PATH, LoadLibraryExW,
    };

    pub(super) fn open(name: &str) -> Result<usize, String> {
        let wide: Vec<u16> = std::ffi::OsStr::new(name)
            .encode_wide()
            .chain(Some(0))
            .collect();
        if wide[..wide.len() - 1].contains(&0) {
            return Err("the name contains a NUL".into());
        }
        // An absolute path searches its own directory for the libraries it depends on; a bare name is searched in
        // the system directory only.
        let flags = if Path::new(name).is_absolute() {
            LOAD_WITH_ALTERED_SEARCH_PATH
        } else if name.contains(['/', '\\']) {
            return Err("a path must be absolute".into());
        } else {
            LOAD_LIBRARY_SEARCH_SYSTEM32
        };
        // SAFETY: a NUL-terminated wide name and no file handle (reserved, null); the module is never freed.
        let module = unsafe { LoadLibraryExW(wide.as_ptr(), std::ptr::null_mut(), flags) };
        if module.is_null() {
            Err(std::io::Error::last_os_error().to_string())
        } else {
            Ok(module as usize)
        }
    }

    pub(super) fn symbol(handle: usize, name: &CStr) -> *mut c_void {
        // SAFETY: a module `open` returned (never freed) and a NUL-terminated name.
        match unsafe { GetProcAddress(handle as HMODULE, name.as_ptr().cast()) } {
            Some(f) => f as usize as *mut c_void,
            None => std::ptr::null_mut(),
        }
    }

    pub(super) fn file_of(address: *mut c_void) -> Option<PathBuf> {
        let mut module: HMODULE = std::ptr::null_mut();
        // SAFETY: the flags ask for the module containing the address, without touching its reference count; an
        // out pointer.
        let ok = unsafe {
            GetModuleHandleExW(
                GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS
                    | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
                address.cast(),
                &mut module,
            )
        };
        if ok == 0 {
            return None;
        }
        // Long paths exceed `MAX_PATH`: grow until the name fits.
        let mut buf = vec![0u16; MAX_PATH as usize];
        loop {
            // SAFETY: `buf` has `buf.len()` elements.
            let n = unsafe { GetModuleFileNameW(module, buf.as_mut_ptr(), buf.len() as u32) };
            if n == 0 {
                return None;
            }
            if (n as usize) < buf.len() {
                buf.truncate(n as usize);
                return Some(PathBuf::from(OsString::from_wide(&buf)));
            }
            let doubled = buf.len() * 2;
            buf.resize(doubled, 0);
        }
    }
}

#[cfg(test)]
#[path = "../tests/unit/loader.rs"]
mod tests;
