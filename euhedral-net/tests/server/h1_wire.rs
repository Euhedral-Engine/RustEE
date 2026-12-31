use super::support::{read_eintr, write_all_eintr};
use std::io::{Read, Write};

pub(super) struct H1Head {
    pub(super) status: u16,
    pub(super) headers: Vec<(String, String)>,
}

impl H1Head {
    pub(super) fn header(&self, name: &str) -> Option<&str> {
        self.headers
            .iter()
            .find(|(k, _)| k.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_str())
    }
}

fn read_until_marker<S: Read>(stream: &mut S, buf: &mut Vec<u8>, marker: &[u8]) -> usize {
    let mut tmp = [0u8; 4096];
    loop {
        if let Some(pos) = buf.windows(marker.len()).position(|w| w == marker) {
            return pos;
        }
        let n = read_eintr(stream, &mut tmp).expect("read while scanning for HTTP/1.1 marker");
        assert!(n > 0, "unexpected EOF while waiting for marker {marker:?}");
        buf.extend_from_slice(&tmp[..n]);
    }
}

pub(super) fn h1_read_head<S: Read>(stream: &mut S, buf: &mut Vec<u8>) -> H1Head {
    let end = read_until_marker(stream, buf, b"\r\n\r\n");
    let head_bytes = buf.drain(..end + 4).collect::<Vec<u8>>();
    let text = std::str::from_utf8(&head_bytes[..end]).expect("utf8 head");
    let mut lines = text.split("\r\n");
    let status_line = lines.next().expect("status line");
    let status: u16 = status_line
        .split_whitespace()
        .nth(1)
        .expect("status code")
        .parse()
        .expect("numeric status");
    let mut headers = Vec::new();
    for line in lines {
        if let Some((k, v)) = line.split_once(':') {
            headers.push((k.trim().to_ascii_lowercase(), v.trim().to_string()));
        }
    }
    H1Head { status, headers }
}

pub(super) fn h1_read_exact_body<S: Read>(
    stream: &mut S,
    buf: &mut Vec<u8>,
    len: usize,
) -> Vec<u8> {
    let mut tmp = [0u8; 4096];
    while buf.len() < len {
        let n = read_eintr(stream, &mut tmp).expect("read fixed body");
        assert!(n > 0, "unexpected EOF reading fixed body");
        buf.extend_from_slice(&tmp[..n]);
    }
    buf.drain(..len).collect()
}

pub(super) fn h1_read_next_chunk<S: Read>(
    stream: &mut S,
    buf: &mut Vec<u8>,
) -> (Option<Vec<u8>>, Vec<(String, String)>) {
    let line_end = read_until_marker(stream, buf, b"\r\n");
    let size_line = buf.drain(..line_end + 2).collect::<Vec<u8>>();
    let size_str = std::str::from_utf8(&size_line[..line_end])
        .expect("utf8 chunk size")
        .split(';')
        .next()
        .unwrap()
        .trim();
    let size = usize::from_str_radix(size_str, 16).expect("hex chunk size");
    if size == 0 {
        let mut trailers = Vec::new();
        loop {
            let t_end = read_until_marker(stream, buf, b"\r\n");
            let t_line = buf.drain(..t_end + 2).collect::<Vec<u8>>();
            if t_end == 0 {
                break;
            }
            let s = std::str::from_utf8(&t_line[..t_end]).expect("utf8 trailer");
            if let Some((k, v)) = s.split_once(':') {
                trailers.push((k.trim().to_ascii_lowercase(), v.trim().to_string()));
            }
        }
        return (None, trailers);
    }
    let mut data = h1_read_exact_body(stream, buf, size + 2);
    assert_eq!(&data[size..], b"\r\n", "chunk CRLF terminator");
    data.truncate(size);
    (Some(data), Vec::new())
}

pub(super) fn h1_exchange_fixed<S: Read + Write>(
    stream: &mut S,
    buf: &mut Vec<u8>,
    raw_request: &[u8],
) -> (H1Head, Vec<u8>) {
    write_all_eintr(stream, raw_request).expect("write h1 request");
    let head = h1_read_head(stream, buf);
    let body = if let Some(cl) = head.header("content-length") {
        let len: usize = cl.parse().expect("content-length");
        h1_read_exact_body(stream, buf, len)
    } else if head
        .header("transfer-encoding")
        .is_some_and(|v| v.to_ascii_lowercase().contains("chunked"))
    {
        let mut out = Vec::new();
        loop {
            let (chunk, _) = h1_read_next_chunk(stream, buf);
            match chunk {
                Some(c) => out.extend_from_slice(&c),
                None => break,
            }
        }
        out
    } else {
        Vec::new()
    };
    (head, body)
}
