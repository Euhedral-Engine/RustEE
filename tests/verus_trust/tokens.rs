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

pub(super) fn tokens(text: &str) -> Vec<Token> {
    scan(text, false)
}

/// Read code tokens, optionally retaining string literals for module paths.
pub(super) fn scan(text: &str, strings: bool) -> Vec<Token> {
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
            let start = i;
            let start_line = line;
            i = quote + 1;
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
                    i += hashes;
                    break;
                }
            }
            if strings {
                out.push(Token {
                    text: chars[start..i].iter().collect(),
                    line: start_line,
                });
            }
        } else if c == '"' || (c == 'b' && chars.get(i + 1) == Some(&'"')) {
            let start = i;
            let start_line = line;
            i += if c == 'b' { 2 } else { 1 };
            while i < chars.len() && chars[i] != '"' {
                if chars[i] == '\\' {
                    i += 1;
                }
                line += usize::from(chars.get(i) == Some(&'\n'));
                i += 1;
            }
            i += 1;
            if strings {
                out.push(Token {
                    text: chars[start..i.min(chars.len())].iter().collect(),
                    line: start_line,
                });
            }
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
            if strings
                && c == 'r'
                && chars.get(i + 1) == Some(&'#')
                && chars.get(i + 2).is_some_and(|&c| is_ident_start(c))
            {
                i += 2;
            }
            while i < chars.len() && is_ident_continue(chars[i]) {
                i += 1;
            }
            let text: String = chars[start..i].iter().collect();
            out.push(Token { text, line });
        } else if c.is_ascii_digit() {
            let start = i;
            i = number_end(&chars, start);
            let text = chars[start..i].iter().collect();
            out.push(Token { text, line });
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

/// Keep numeric spelling and leave range operators and field access as separate tokens.
fn number_end(chars: &[char], start: usize) -> usize {
    let mut end = start + 1;
    let decimal = !(chars[start] == '0' && matches!(chars.get(end), Some('b' | 'o' | 'x')));
    while chars
        .get(end)
        .is_some_and(|c| c.is_ascii_digit() || *c == '_')
    {
        end += 1;
    }
    if decimal
        && chars.get(end) == Some(&'.')
        && !chars
            .get(end + 1)
            .is_some_and(|c| *c == '.' || is_ident_start(*c))
    {
        end += 1;
        while chars
            .get(end)
            .is_some_and(|c| c.is_ascii_digit() || *c == '_')
        {
            end += 1;
        }
    }
    if decimal && matches!(chars.get(end), Some('e' | 'E')) {
        end += 1;
        if matches!(chars.get(end), Some('+' | '-')) {
            end += 1;
        }
    }
    while chars.get(end).is_some_and(|c| is_ident_continue(*c)) {
        end += 1;
    }
    end
}
