//! The label of a file: its first line is exactly `// verus: proven` or `// verus: trusted`; a file without one is
//! plain. A label anywhere else, or one spelled otherwise, is refused, so a mistyped label never leaves a file plain
//! without notice.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Label {
    Proven,
    Trusted,
    Plain,
}

const PROVEN: &str = concat!("// verus", ": proven");
const TRUSTED: &str = concat!("// verus", ": trusted");

/// The label of `text`, and a problem for each line that looks like a label but is not the first line's exact one.
pub(super) fn label(text: &str) -> (Label, Vec<(usize, String)>) {
    let mut lines = text.lines();
    let first = lines.next().unwrap_or("");
    let found = match first {
        PROVEN => Label::Proven,
        TRUSTED => Label::Trusted,
        _ => Label::Plain,
    };
    let skip = usize::from(found != Label::Plain);
    let problems = text
        .lines()
        .enumerate()
        .skip(skip)
        .filter(|(_, line)| looks_like_label(line))
        .map(|(at, line)| {
            (
                at + 1,
                format!(
                    "`{}` is not a label: a label is the first line, exactly `{PROVEN}` or `{TRUSTED}`",
                    line.trim()
                ),
            )
        })
        .collect();
    (found, problems)
}

/// Whether `line` is a comment whose text starts with `verus:`, in any case or spacing.
fn looks_like_label(line: &str) -> bool {
    let line = line.trim_start();
    if !line.starts_with("//") {
        return false;
    }
    let rest = line
        .trim_start_matches(['/', '!'])
        .trim_start()
        .to_lowercase();
    rest.strip_prefix("verus")
        .is_some_and(|after| after.trim_start().starts_with(':'))
}
