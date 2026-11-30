//! The writer: [`write_response`] and [`write_response_head`] for a server, [`write_request`] for a client, and
//! [`write_continue`]; for a body sent in pieces, [`write_chunked_head`], [`write_chunk`] and [`write_last_chunk`].
//!
//! Every message is written as HTTP/1.1. The writer owns the framing: it sets `Content-Length` from the body,
//! sets `Connection` from the [`ConnectionMode`] the caller passes, and refuses a message whose headers already
//! hold `Content-Length`, `Transfer-Encoding` or `Connection`. It refuses, rather than repairs, anything that
//! could put a CR or LF (or another control character) into the output: a method, target, reason phrase, header
//! name or header value that is invalid is an error, and nothing is appended to the output. A request is written
//! only if this crate's parser would accept it: it needs exactly one valid `Host` and a target that is valid for
//! its method.
//!
//! A response to a HEAD request has no body but the length the body would have: [`write_response_head`] writes
//! the head with that length given explicitly and no body.
//!
//! A body whose length is not known when the head is written is sent in the chunked coding: the head from
//! [`write_chunked_head`] says `Transfer-Encoding: chunked` and carries no `Content-Length`; each piece of the body
//! is framed by [`write_chunk`] and the body is ended by [`write_last_chunk`].

use crate::message::{
    ConnectionMode, Headers, Request, Response, WriteError, status_has_no_body, target_form,
    valid_host_value,
};

fn valid_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b))
}

fn valid_value(value: &str) -> bool {
    let bytes = value.as_bytes();
    let edge = |b: Option<&u8>| b.is_some_and(|b| *b == b' ' || *b == b'\t');
    bytes
        .iter()
        .all(|&b| b == b'\t' || (0x20..=0x7e).contains(&b))
        && !edge(bytes.first())
        && !edge(bytes.last())
}

fn check_headers(headers: &Headers) -> Result<(), WriteError> {
    for (name, value) in headers.iter() {
        if !valid_name(name) {
            return Err(WriteError::BadHeaderName);
        }
        if ["content-length", "transfer-encoding", "connection"]
            .iter()
            .any(|r| name.eq_ignore_ascii_case(r))
        {
            return Err(WriteError::ReservedHeader);
        }
        if !valid_value(value) {
            return Err(WriteError::BadHeaderValue);
        }
    }
    Ok(())
}

/// Appends `value` in base-10 ASCII directly into `out` without allocating.
fn push_decimal(out: &mut Vec<u8>, mut value: u64) {
    let mut digits = [0u8; 20];
    let mut at = digits.len();
    loop {
        at -= 1;
        digits[at] = b'0' + (value % 10) as u8;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    out.extend_from_slice(&digits[at..]);
}

fn push_headers(
    out: &mut Vec<u8>,
    headers: &Headers,
    length: Option<u64>,
    chunked: bool,
    connection: ConnectionMode,
) {
    for (name, value) in headers.iter() {
        out.extend_from_slice(name.as_bytes());
        out.extend_from_slice(b": ");
        out.extend_from_slice(value.as_bytes());
        out.extend_from_slice(b"\r\n");
    }
    if let Some(length) = length {
        out.extend_from_slice(b"Content-Length: ");
        push_decimal(out, length);
        out.extend_from_slice(b"\r\n");
    }
    if chunked {
        out.extend_from_slice(b"Transfer-Encoding: chunked\r\n");
    }
    match connection {
        ConnectionMode::Close => out.extend_from_slice(b"Connection: close\r\n"),
        ConnectionMode::KeepAlive => out.extend_from_slice(b"Connection: keep-alive\r\n"),
        ConnectionMode::Unspecified => {}
    }
    out.extend_from_slice(b"\r\n");
}

fn check_response(response: &Response) -> Result<(), WriteError> {
    if !(100..600).contains(&response.status) {
        return Err(WriteError::BadStatus);
    }
    if !response
        .reason
        .bytes()
        .all(|b| b == b'\t' || (0x20..=0x7e).contains(&b))
    {
        return Err(WriteError::BadReason);
    }
    check_headers(&response.headers)
}

/// An interim (1xx) response never carries `Connection: close` or `keep-alive`: it does not end or keep anything,
/// the final response does. The mode is ignored for it.
fn interim_mode(response: &Response, connection: ConnectionMode) -> ConnectionMode {
    if response.status < 200 {
        ConnectionMode::Unspecified
    } else {
        connection
    }
}

fn push_status_line(out: &mut Vec<u8>, response: &Response) {
    out.extend_from_slice(b"HTTP/1.1 ");
    push_decimal(out, u64::from(response.status));
    out.push(b' ');
    out.extend_from_slice(response.reason.as_bytes());
    out.extend_from_slice(b"\r\n");
}

/// Appends a response to `out`. `connection` (ignored for a 1xx) adds `Connection: close` or `Connection: keep-alive`, or nothing. A
/// status without a body (1xx, 204, 304) is written without `Content-Length` and must have no body. On an error
/// `out` is unchanged.
pub fn write_response(
    response: &Response,
    connection: ConnectionMode,
    out: &mut Vec<u8>,
) -> Result<(), WriteError> {
    check_response(response)?;
    let no_body = status_has_no_body(response.status);
    if no_body && !response.body.is_empty() {
        return Err(WriteError::BodyNotAllowed);
    }
    push_status_line(out, response);
    let length = (!no_body).then_some(response.body.len() as u64);
    push_headers(
        out,
        &response.headers,
        length,
        false,
        interim_mode(response, connection),
    );
    out.extend_from_slice(&response.body);
    Ok(())
}

/// Appends the head of a response and no body, for the answer to a HEAD request (or any head that is sent before
/// its body): `content_length` is the length the body has, or `None` for no `Content-Length` line. The response's
/// own body must be empty. A 1xx or 204 takes no length; a 304 may have one. On an error `out` is unchanged.
pub fn write_response_head(
    response: &Response,
    content_length: Option<u64>,
    connection: ConnectionMode,
    out: &mut Vec<u8>,
) -> Result<(), WriteError> {
    check_response(response)?;
    let no_length = response.status < 200 || response.status == 204;
    if !response.body.is_empty() || (no_length && content_length.is_some()) {
        return Err(WriteError::BodyNotAllowed);
    }
    push_status_line(out, response);
    push_headers(
        out,
        &response.headers,
        content_length,
        false,
        interim_mode(response, connection),
    );
    Ok(())
}

/// Appends the head of a response whose body follows in the chunked coding: the status line, the headers,
/// `Transfer-Encoding: chunked` and no `Content-Length`, then the `Connection` line `connection` asks for. The
/// response's own body is not written (the caller frames it with [`write_chunk`]). A status without a body (1xx,
/// 204, 304) is refused with [`WriteError::BodyNotAllowed`]. On an error `out` is unchanged.
pub fn write_chunked_head(
    response: &Response,
    connection: ConnectionMode,
    out: &mut Vec<u8>,
) -> Result<(), WriteError> {
    check_response(response)?;
    if status_has_no_body(response.status) {
        return Err(WriteError::BodyNotAllowed);
    }
    push_status_line(out, response);
    push_headers(out, &response.headers, None, true, connection);
    Ok(())
}

/// Appends `piece` as one chunk: its length in lowercase hexadecimal, CRLF, the bytes, CRLF. An empty piece appends
/// nothing, since a chunk of length zero is the last chunk and would end the body ([`write_last_chunk`]).
pub fn write_chunk(piece: &[u8], out: &mut Vec<u8>) {
    if piece.is_empty() {
        return;
    }
    let mut digits = [0u8; 16];
    let mut at = digits.len();
    let mut left = piece.len();
    while left > 0 {
        at -= 1;
        digits[at] = b"0123456789abcdef"[left & 0xf];
        left >>= 4;
    }
    out.reserve(digits.len() - at + piece.len() + 4);
    out.extend_from_slice(&digits[at..]);
    out.extend_from_slice(b"\r\n");
    out.extend_from_slice(piece);
    out.extend_from_slice(b"\r\n");
}

/// Appends the last chunk, `0` CRLF CRLF, which ends a chunked body (there are no trailers).
pub fn write_last_chunk(out: &mut Vec<u8>) {
    out.extend_from_slice(b"0\r\n\r\n");
}

/// Appends a request to `out`. `Content-Length` is written when there is a body, and for POST, PUT and PATCH
/// without one (as `0`). The request is written as HTTP/1.1 whatever its version, and needs exactly one valid
/// `Host` header (empty only for an authority that is missing) and a target valid for its method. On an error `out`
/// is unchanged.
pub fn write_request(
    request: &Request,
    connection: ConnectionMode,
    out: &mut Vec<u8>,
) -> Result<(), WriteError> {
    let method = request.method.as_str();
    if !valid_name(method) {
        return Err(WriteError::BadMethod);
    }
    if target_form(&request.method, &request.target).is_none() {
        return Err(WriteError::BadTarget);
    }
    check_headers(&request.headers)?;
    let mut hosts = request.headers.get_all("Host");
    match (hosts.next(), hosts.next()) {
        (Some(host), None) if valid_host_value(host) => {}
        _ => return Err(WriteError::BadHost),
    }
    out.extend_from_slice(method.as_bytes());
    out.push(b' ');
    out.extend_from_slice(request.target.as_bytes());
    out.extend_from_slice(b" HTTP/1.1\r\n");
    let needs_length = !request.body.is_empty() || matches!(method, "POST" | "PUT" | "PATCH");
    push_headers(
        out,
        &request.headers,
        needs_length.then_some(request.body.len() as u64),
        false,
        connection,
    );
    out.extend_from_slice(&request.body);
    Ok(())
}

/// Appends the interim `100 Continue` response.
pub fn write_continue(out: &mut Vec<u8>) {
    out.extend_from_slice(b"HTTP/1.1 100 Continue\r\n\r\n");
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::message::Method;

    #[test]
    fn push_decimal_formats_boundary_values_without_leading_zeros() {
        let cases = [
            (0u64, "0"),
            (1, "1"),
            (9, "9"),
            (10, "10"),
            (99, "99"),
            (100, "100"),
            (204, "204"),
            (599, "599"),
            (999_999_999, "999999999"),
            (u64::from(u32::MAX), "4294967295"),
            (u64::MAX - 1, "18446744073709551614"),
            (u64::MAX, "18446744073709551615"),
        ];
        let mut out = Vec::with_capacity(32);
        let ptr = out.as_ptr();
        let cap = out.capacity();
        for (value, expected) in cases {
            out.clear();
            push_decimal(&mut out, value);
            assert_eq!(out, expected.as_bytes());
        }
        assert_eq!(out.as_ptr(), ptr);
        assert_eq!(out.capacity(), cap);
    }

    #[test]
    fn writer_formats_edge_statuses_large_content_lengths_and_preserves_presized_buffer() {
        let mut out = Vec::with_capacity(1024);
        let ptr = out.as_ptr();
        let cap = out.capacity();

        // Status boundaries (100, 199, 200, 204, 304, 599) and empty reason phrase.
        for (status, reason, length, mode, expected) in [
            (
                100u16,
                "Continue",
                None,
                ConnectionMode::Close,
                &b"HTTP/1.1 100 Continue\r\n\r\n"[..],
            ),
            (
                199,
                "",
                None,
                ConnectionMode::KeepAlive,
                &b"HTTP/1.1 199 \r\n\r\n"[..],
            ),
            (
                204,
                "No Content",
                None,
                ConnectionMode::Unspecified,
                &b"HTTP/1.1 204 No Content\r\n\r\n"[..],
            ),
            (
                304,
                "Not Modified",
                Some(u64::MAX),
                ConnectionMode::KeepAlive,
                &b"HTTP/1.1 304 Not Modified\r\nContent-Length: 18446744073709551615\r\nConnection: keep-alive\r\n\r\n"[..],
            ),
            (
                599,
                "Custom Edge",
                Some(0),
                ConnectionMode::Close,
                &b"HTTP/1.1 599 Custom Edge\r\nContent-Length: 0\r\nConnection: close\r\n\r\n"[..],
            ),
        ] {
            out.clear();
            let mut resp = Response::with_status(status);
            resp.reason = reason.to_string();
            write_response_head(&resp, length, mode, &mut out).expect("valid response head");
            assert_eq!(out, expected);
        }

        // Request line with custom method, headers, and body.
        out.clear();
        let req = Request::new(Method::Post, "/submit?a=1&b=2")
            .header("Host", "example.com:8080")
            .header("X-Id", "42")
            .with_body("hello");
        write_request(&req, ConnectionMode::Close, &mut out).expect("valid request");
        assert_eq!(
            out,
            b"POST /submit?a=1&b=2 HTTP/1.1\r\nHost: example.com:8080\r\nX-Id: 42\r\nContent-Length: 5\r\nConnection: close\r\n\r\nhello"
        );

        // Response with body.
        out.clear();
        let resp = Response::with_status(200)
            .header("Content-Type", "application/octet-stream")
            .with_body(b"payload".to_vec());
        write_response(&resp, ConnectionMode::KeepAlive, &mut out).expect("valid response");
        assert_eq!(
            out,
            b"HTTP/1.1 200 OK\r\nContent-Type: application/octet-stream\r\nContent-Length: 7\r\nConnection: keep-alive\r\n\r\npayload"
        );

        assert_eq!(out.as_ptr(), ptr);
        assert_eq!(out.capacity(), cap);
    }
}
