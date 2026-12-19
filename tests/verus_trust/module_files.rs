//! Module files: which file a `mod` or `#[path]` lands in, and which workspace member a file belongs to.

use std::collections::BTreeMap;

use super::items::group;
use super::tokens::{Token, is};

/// `target` joined to the directory of `file`, with `.` and `..` folded, as a path from the workspace root. `None` when
/// it leaves the workspace.
pub(super) fn resolve(file: &str, target: &str) -> Option<String> {
    let mut parts: Vec<&str> = file.split('/').collect();
    parts.pop();
    let target = target.replace('\\', "/");
    for part in target.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.pop()?;
            }
            name => parts.push(name),
        }
    }
    Some(parts.join("/"))
}

/// The member directory a workspace path is in.
pub(super) fn member_of(path: &str) -> &str {
    path.split('/').next().unwrap_or("")
}

/// The inline modules (`mod x { .. }`) around token `at`, outermost first.
pub(super) fn inline_modules(tokens: &[Token], at: usize) -> Vec<&str> {
    let mut around = Vec::new();
    for k in 1..at.min(tokens.len()) {
        if is(tokens, k - 1, "mod")
            && is(tokens, k + 1, "{")
            && k + 1 + group(tokens, k + 1).len() > at
        {
            around.push(tokens[k].text.as_str());
        }
    }
    around
}

/// Whether `tokens` declare `mod name;` outside any inline module.
pub(super) fn declares_module(tokens: &[Token], name: &str) -> bool {
    (1..tokens.len()).any(|k| {
        is(tokens, k - 1, "mod")
            && tokens[k].text == name
            && is(tokens, k + 1, ";")
            && inline_modules(tokens, k).is_empty()
    })
}

/// Whether a file takes source from another (`#[path = ..]`, `include!`), so its modules are not where their names say.
pub(super) fn moves_modules(tokens: &[Token]) -> bool {
    tokens.iter().any(|t| t.text.starts_with('"'))
}

/// The folder a file's child modules are in.
pub(super) fn module_folder(file: &str) -> String {
    match file.rsplit_once('/') {
        Some((dir, "mod.rs" | "lib.rs" | "main.rs")) => dir.to_owned(),
        _ => file.trim_end_matches(".rs").to_owned(),
    }
}

/// The file of the module `name` that `file` declares, when it declares it plainly.
pub(super) fn child_file(
    all: &BTreeMap<&str, Vec<Token>>,
    file: &str,
    name: &str,
) -> Option<String> {
    let tokens = all.get(file)?;
    if !declares_module(tokens, name) || moves_modules(tokens) {
        return None;
    }
    let folder = module_folder(file);
    [
        format!("{folder}/{name}.rs"),
        format!("{folder}/{name}/mod.rs"),
    ]
    .into_iter()
    .find(|f| all.contains_key(f.as_str()))
}

/// The file of the module that is the parent of `file`'s, when that file declares it plainly.
pub(super) fn parent_file(all: &BTreeMap<&str, Vec<Token>>, file: &str) -> Option<String> {
    let (folder, name) = file.rsplit_once('/')?;
    let (folder, name) = if name == "mod.rs" {
        folder.rsplit_once('/')?
    } else {
        (folder, name.trim_end_matches(".rs"))
    };
    if name == "lib" || name == "main" {
        return None;
    }
    let parent = if folder.ends_with("/src") {
        format!("{folder}/lib.rs")
    } else {
        [format!("{folder}.rs"), format!("{folder}/mod.rs")]
            .into_iter()
            .find(|f| all.contains_key(f.as_str()))?
    };
    child_file(all, &parent, name)
        .filter(|child| child == file)
        .map(|_| parent)
}

/// The file a path from `crate`, `self` or `super` written at token `at` of `file` lands in: where its last module is
/// (an item, an inline module or an enum stays in its file). `None` when it cannot be followed from the source alone.
pub(super) fn landing(
    all: &BTreeMap<&str, Vec<Token>>,
    file: &str,
    at: usize,
    path: &[&str],
) -> Option<String> {
    let tokens = all.get(file)?;
    let mut inline = inline_modules(tokens, at).len();
    let mut here = file.to_owned();
    let mut rest = path;
    match path.first().copied() {
        Some("crate") => {
            here = format!("{}/src/lib.rs", member_of(file));
            inline = 0;
            rest = &path[1..];
        }
        Some("self") => rest = &path[1..],
        Some("super") => {}
        _ => return None,
    }
    let mut supers = 0;
    while rest.first() == Some(&"super") {
        rest = &rest[1..];
        supers += 1;
    }
    for _ in 0..supers {
        if inline > 0 {
            inline -= 1;
        } else {
            here = parent_file(all, &here)?;
        }
    }
    for name in rest {
        let in_file = all.get(here.as_str())?;
        let declared = (1..in_file.len()).any(|k| {
            is(in_file, k - 1, "mod") && in_file[k].text == *name && is(in_file, k + 1, ";")
        });
        if inline == 0 && declared {
            here = child_file(all, &here, name)?;
        } else if declared {
            return None;
        } else {
            return Some(here);
        }
    }
    Some(here)
}
