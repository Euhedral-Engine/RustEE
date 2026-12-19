//! The token reader: each source file becomes tokens with their lines, comments and the contents of strings and
//! characters dropped, so a name in a comment or a string is never read as code.

/// One token of a source file with the line it starts on. Comments and the contents of strings and characters are gone.
#[derive(Debug, Clone, PartialEq)]
pub(super) struct Token {
    pub(super) text: String,
    pub(super) line: usize,
}

pub(super) fn is_ident_start(c: char) -> bool {
    c.is_alphabetic() || c == '_'
}

pub(super) fn is_ident_continue(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// The number of `#` that open a raw string at `chars[at]` (`r"`, `r#"`, `br##"`), with the offset of its `"`.
pub(super) fn raw_string_start(chars: &[char], at: usize) -> Option<(usize, usize)> {
    let mut i = at;
    if chars.get(i) == Some(&'b') {
        i += 1;
    }
    if chars.get(i) != Some(&'r') {
        return None;
    }
    i += 1;
    let hashes = chars[i..].iter().take_while(|c| **c == '#').count();
    (chars.get(i + hashes) == Some(&'"')).then_some((hashes, i + hashes))
}

/// Whether the string that follows `out` is a feature's name: `feature = ".."`, which the scan keeps as `@name`.
pub(super) fn names_feature(out: &[Token]) -> bool {
    let at = |back: usize| out.len().checked_sub(back).map(|k| out[k].text.as_str());
    at(1) == Some("=") && at(2) == Some("feature")
}

/// Whether the string that follows `out` names a source file: `path = ".."` or `include!(".."`.
pub(super) fn names_source_file(out: &[Token]) -> bool {
    let at = |back: usize| out.len().checked_sub(back).map(|k| out[k].text.as_str());
    (at(1) == Some("=") && at(2) == Some("path"))
        || (at(1) == Some("(") && at(2) == Some("!") && at(3) == Some("include"))
}

pub(super) fn tokens(text: &str) -> Vec<Token> {
    let chars: Vec<char> = text.chars().collect();
    let mut out = Vec::new();
    let (mut i, mut line) = (0, 1);
    while i < chars.len() {
        let c = chars[i];
        if c == '\n' {
            line += 1;
            i += 1;
        } else if c.is_whitespace() {
            i += 1;
        } else if c == '/' && chars.get(i + 1) == Some(&'/') {
            while i < chars.len() && chars[i] != '\n' {
                i += 1;
            }
        } else if c == '/' && chars.get(i + 1) == Some(&'*') {
            let mut depth = 0;
            while i < chars.len() {
                if chars[i] == '/' && chars.get(i + 1) == Some(&'*') {
                    depth += 1;
                    i += 2;
                } else if chars[i] == '*' && chars.get(i + 1) == Some(&'/') {
                    depth -= 1;
                    i += 2;
                    if depth == 0 {
                        break;
                    }
                } else {
                    line += usize::from(chars[i] == '\n');
                    i += 1;
                }
            }
        } else if let Some((hashes, quote)) = raw_string_start(&chars, i) {
            i = quote + 1;
            let (start, start_line) = (i, line);
            let mut end = chars.len();
            while i < chars.len() {
                let closes = chars[i] == '"'
                    && chars[i + 1..]
                        .iter()
                        .take(hashes)
                        .filter(|c| **c == '#')
                        .count()
                        == hashes;
                line += usize::from(chars[i] == '\n');
                i += 1;
                if closes {
                    end = i - 1;
                    i += hashes;
                    break;
                }
            }
            if names_source_file(&out) {
                let text: String = chars[start..end].iter().collect();
                out.push(Token {
                    text: format!("\"{text}"),
                    line: start_line,
                });
            }
        } else if c == '"' || (c == 'b' && chars.get(i + 1) == Some(&'"')) {
            i += if c == 'b' { 2 } else { 1 };
            let (start, start_line) = (i, line);
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\\' {
                    i += 1;
                }
                line += usize::from(chars.get(i) == Some(&'\n'));
                i += 1;
            }
            // The strings the scan reads: where a file takes source from another file, and a feature's name.
            let text: String = chars[start..i.min(chars.len())].iter().collect();
            if names_source_file(&out) {
                out.push(Token {
                    text: format!("\"{text}"),
                    line: start_line,
                });
            } else if names_feature(&out) {
                out.push(Token {
                    text: format!("@{text}"),
                    line: start_line,
                });
            }
            i += 1;
        } else if c == '\'' {
            // A lifetime (`'a`) has no closing quote; a character literal does.
            let next = chars.get(i + 1).copied().unwrap_or(' ');
            let lifetime = is_ident_start(next) && chars.get(i + 2) != Some(&'\'');
            i += 1;
            if !lifetime {
                while i < chars.len() && chars[i] != '\'' {
                    i += if chars[i] == '\\' { 2 } else { 1 };
                }
                i += 1;
            }
        } else if is_ident_start(c) {
            let start = i;
            while i < chars.len() && is_ident_continue(chars[i]) {
                i += 1;
            }
            let text: String = chars[start..i].iter().collect();
            out.push(Token { text, line });
        } else if c.is_ascii_digit() {
            while i < chars.len() && (is_ident_continue(chars[i]) || chars[i] == '.') {
                i += 1;
            }
            out.push(Token {
                text: "0".to_owned(),
                line,
            });
        } else if c == ':' && chars.get(i + 1) == Some(&':') {
            out.push(Token {
                text: "::".to_owned(),
                line,
            });
            i += 2;
        } else {
            out.push(Token {
                text: c.to_string(),
                line,
            });
            i += 1;
        }
    }
    out
}

pub(super) fn is(tokens: &[Token], at: usize, text: &str) -> bool {
    tokens.get(at).is_some_and(|t| t.text == text)
}

/// Findings, each with the line it is on.
pub(super) type Lines = Vec<(String, usize)>;

#[test]
fn the_tokenizer_drops_comments_and_strings_and_keeps_lines() {
    let text = "// AtomicInvariant\n/* a /* nested */ atomic_ghost */\nlet s = \"AtomicInvariant\";\nlet r = r#\"a \"quote\" \
                atomic_ghost\"#;\nlet c = '\\'';\nfn f<'a>(x: &'a u8) {}\nlet real = AtomicInvariant;\n";
    let names: Vec<Token> = tokens(text)
        .into_iter()
        .filter(|t| t.text == "AtomicInvariant")
        .collect();
    assert_eq!(names.len(), 1, "{names:?}");
    assert_eq!(names[0].line, 7);
    assert!(tokens(text).iter().all(|t| t.text != "atomic_ghost"));
}
