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
