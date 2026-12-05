use crate::message::{
    Authority, HeaderName, HeaderValue, KnownHeader, Method, RequestHead, Scheme,
};
use crate::piece::Piece;

use super::{
    CredentialStripRule, RedirectConfig, RedirectConfigError, RedirectError, RedirectOutcome,
    RedirectSanitizer, resolve_location,
};

fn base_request(scheme: Scheme, authority: &'static str, target: &'static str) -> RequestHead {
    let mut head = RequestHead::new(Method::Get, Piece::from_static(target.as_bytes()))
        .with_scheme(scheme)
        .with_authority(Authority::parse_static(authority).expect("valid authority"));
    head.headers.push(
        KnownHeader::Host,
        HeaderValue::from_static(authority).unwrap(),
    );
    head.headers.push(
        KnownHeader::Authorization,
        HeaderValue::from_static("Bearer secret").unwrap(),
    );
    head.headers.push(
        KnownHeader::Cookie,
        HeaderValue::from_static("sid=abc").unwrap(),
    );
    head.headers.push(
        KnownHeader::ProxyAuthorization,
        HeaderValue::from_static("Basic p").unwrap(),
    );
    head.headers.push(
        HeaderName::from_static("x-custom-secret").unwrap(),
        HeaderValue::from_static("hidden")
            .unwrap()
            .with_sensitive(true),
    );
    head.headers.push(
        HeaderName::from_static("x-api-key").unwrap(),
        HeaderValue::from_static("k123").unwrap(),
    );
    head.headers.push(
        KnownHeader::Accept,
        HeaderValue::from_static("application/json").unwrap(),
    );
    head
}

#[test]
fn credential_strip_rule_discriminants_round_trip() {
    for raw in 0..CredentialStripRule::COUNT as u8 {
        let v = CredentialStripRule::from_u8(raw).expect("valid discriminant");
        assert_eq!(v as u8, raw);
    }
    assert_eq!(
        CredentialStripRule::from_u8(CredentialStripRule::COUNT as u8),
        None
    );
}

#[test]
fn redirect_config_validation_rejects_host_in_extra_sensitive() {
    assert!(RedirectConfig::default().validate().is_ok());
    let bad = RedirectConfig {
        extra_sensitive_headers: vec![HeaderName::Known(KnownHeader::Host)],
        ..RedirectConfig::default()
    };
    assert_eq!(
        bad.validate(),
        Err(RedirectConfigError::ForbiddenExtraSensitiveHeader(
            KnownHeader::Host
        ))
    );
}

#[test]
fn rfc3986_resolve_location_covers_absolute_relative_dot_segments_and_rejects_bad() {
    let base_auth = Authority::parse_static("example.com").unwrap();
    let base_target = b"/b/c/d;p?q=1";

    let cases: &[(&[u8], Scheme, &str, &[u8])] = &[
        (
            b"https://other.example:8443/x?y=2#frag",
            Scheme::Https,
            "other.example:8443",
            b"/x?y=2",
        ),
        (
            b"HTTPS://UPPER.EXAMPLE",
            Scheme::Https,
            "UPPER.EXAMPLE",
            b"/",
        ),
        (
            b"//cdn.example/assets/a.js#top",
            Scheme::Http,
            "cdn.example",
            b"/assets/a.js",
        ),
        (b"//[::1]:8080/v1/../v2", Scheme::Http, "[::1]:8080", b"/v2"),
        (
            b"/abs/path?k=v#h",
            Scheme::Http,
            "example.com",
            b"/abs/path?k=v",
        ),
        (b"g", Scheme::Http, "example.com", b"/b/c/g"),
        (b"./g", Scheme::Http, "example.com", b"/b/c/g"),
        (b"g/", Scheme::Http, "example.com", b"/b/c/g/"),
        (b"?y=9", Scheme::Http, "example.com", b"/b/c/d;p?y=9"),
        (b"#section", Scheme::Http, "example.com", b"/b/c/d;p?q=1"),
        (b"g#s", Scheme::Http, "example.com", b"/b/c/g"),
        (b".", Scheme::Http, "example.com", b"/b/c/"),
        (b"..", Scheme::Http, "example.com", b"/b/"),
        (b"../g", Scheme::Http, "example.com", b"/b/g"),
        (b"../..", Scheme::Http, "example.com", b"/"),
        (b"../../../g", Scheme::Http, "example.com", b"/g"),
        (b"/a/b/c/./../../g", Scheme::Http, "example.com", b"/a/g"),
        (
            b"mid/content=5/../6",
            Scheme::Http,
            "example.com",
            b"/b/c/mid/6",
        ),
    ];

    for &(loc, exp_scheme, exp_auth, exp_target) in cases {
        let resolved = resolve_location(Scheme::Http, &base_auth, base_target, loc)
            .unwrap_or_else(|e| panic!("failed to resolve {:?}: {e}", std::str::from_utf8(loc)));
        assert_eq!(resolved.scheme, exp_scheme, "loc={loc:?}");
        assert_eq!(resolved.authority.as_str(), exp_auth, "loc={loc:?}");
        assert_eq!(resolved.target.as_slice(), exp_target, "loc={loc:?}");
    }

    // Rejected schemes, empty, CRLF, spaces, and userinfo.
    assert_eq!(
        resolve_location(Scheme::Http, &base_auth, base_target, b""),
        Err(RedirectError::EmptyLocation)
    );
    for bad in [
        &b"/ok\r\nEvil: 1"[..],
        &b"/has space"[..],
        &b"http:missing-slashes"[..],
    ] {
        assert_eq!(
            resolve_location(Scheme::Http, &base_auth, base_target, bad),
            Err(RedirectError::InvalidLocation)
        );
    }
    for bad_scheme in [
        &b"ftp://example.com/a"[..],
        &b"file:///etc/passwd"[..],
        &b"javascript:alert(1)"[..],
        &b"data:text/plain,hi"[..],
    ] {
        assert_eq!(
            resolve_location(Scheme::Http, &base_auth, base_target, bad_scheme),
            Err(RedirectError::UnsupportedScheme)
        );
    }
    assert!(matches!(
        resolve_location(
            Scheme::Https,
            &base_auth,
            base_target,
            b"https://user:pass@example.com/a"
        ),
        Err(RedirectError::InvalidAuthority(_))
    ));
}

#[test]
fn credential_strip_rule_matrix_covers_all_three_modes() {
    let extra = vec![HeaderName::from_static("x-api-key").unwrap()];

    // Helper asserting whether all sensitive headers survived or were stripped.
    let check = |rule: CredentialStripRule,
                 allow_downgrade: bool,
                 from_scheme: Scheme,
                 from_auth: &'static str,
                 location: &[u8],
                 expect_stripped: bool| {
        let cfg = RedirectConfig {
            allow_https_to_http: allow_downgrade,
            credential_rule: rule,
            extra_sensitive_headers: extra.clone(),
            ..RedirectConfig::default()
        };
        let prev = base_request(from_scheme, from_auth, "/start");
        let outcome = RedirectSanitizer::next_request(&cfg, &prev, true, 302, Some(location), 0)
            .expect("redirect must succeed");
        let RedirectOutcome::Follow {
            request,
            credentials_stripped,
            ..
        } = outcome
        else {
            panic!("expected Follow");
        };
        assert_eq!(credentials_stripped, expect_stripped);
        assert!(request.headers.contains_known(KnownHeader::Accept));
        assert_eq!(
            request.headers.contains_known(KnownHeader::Authorization),
            !expect_stripped
        );
        assert_eq!(
            request.headers.contains_known(KnownHeader::Cookie),
            !expect_stripped
        );
        assert_eq!(
            request
                .headers
                .contains_known(KnownHeader::ProxyAuthorization),
            !expect_stripped
        );
        assert_eq!(
            request
                .headers
                .contains(&HeaderName::from_static("x-custom-secret").unwrap()),
            !expect_stripped
        );
        assert_eq!(
            request
                .headers
                .contains(&HeaderName::from_static("x-api-key").unwrap()),
            !expect_stripped
        );
        request
    };

    // 1. Same-origin redirect (case-insensitive host + implicit vs explicit default port).
    let req = check(
        CredentialStripRule::CrossOriginOrSchemeDowngrade,
        false,
        Scheme::Https,
        "example.com",
        b"https://EXAMPLE.COM:443/next",
        false,
    );
    assert_eq!(
        req.headers
            .get_known(KnownHeader::Host)
            .map(HeaderValue::as_str),
        Some("EXAMPLE.COM:443")
    );
    // AlwaysStrip strips even on same-origin.
    check(
        CredentialStripRule::AlwaysStrip,
        false,
        Scheme::Https,
        "example.com",
        b"/same-origin",
        true,
    );
    // SameHostPreservePortChange keeps credentials on same-origin.
    check(
        CredentialStripRule::SameHostPreservePortChange,
        false,
        Scheme::Https,
        "example.com",
        b"/same-origin",
        false,
    );

    // 2. Same host, different port.
    check(
        CredentialStripRule::CrossOriginOrSchemeDowngrade,
        false,
        Scheme::Https,
        "example.com:8443",
        b"https://example.com:9443/next",
        true,
    );
    check(
        CredentialStripRule::AlwaysStrip,
        false,
        Scheme::Https,
        "example.com:8443",
        b"https://example.com:9443/next",
        true,
    );
    check(
        CredentialStripRule::SameHostPreservePortChange,
        false,
        Scheme::Https,
        "example.com:8443",
        b"https://example.com:9443/next",
        false,
    );

    // 3. Cross-host (including trailing dot -- no trailing-dot normalization!).
    for rule in [
        CredentialStripRule::CrossOriginOrSchemeDowngrade,
        CredentialStripRule::AlwaysStrip,
        CredentialStripRule::SameHostPreservePortChange,
    ] {
        check(
            rule,
            false,
            Scheme::Https,
            "example.com",
            b"https://other.com/next",
            true,
        );
        check(
            rule,
            false,
            Scheme::Https,
            "example.com",
            b"https://example.com./next",
            true,
        );
    }

    // 4. https -> http downgrade when explicitly allowed STILL strips under ALL 3 rules.
    for rule in [
        CredentialStripRule::CrossOriginOrSchemeDowngrade,
        CredentialStripRule::AlwaysStrip,
        CredentialStripRule::SameHostPreservePortChange,
    ] {
        check(
            rule,
            true,
            Scheme::Https,
            "example.com",
            b"http://example.com/plain",
            true,
        );
    }

    // 5. http -> https upgrade strips under CrossOriginOrSchemeDowngrade and AlwaysStrip,
    // and preserves under SameHostPreservePortChange.
    check(
        CredentialStripRule::CrossOriginOrSchemeDowngrade,
        false,
        Scheme::Http,
        "example.com",
        b"https://example.com/upgraded",
        true,
    );
    check(
        CredentialStripRule::AlwaysStrip,
        false,
        Scheme::Http,
        "example.com",
        b"https://example.com/upgraded",
        true,
    );
    check(
        CredentialStripRule::SameHostPreservePortChange,
        false,
        Scheme::Http,
        "example.com",
        b"https://example.com/upgraded",
        false,
    );
}

#[test]
fn https_to_http_downgrade_refused_by_default() {
    let cfg = RedirectConfig::default();
    let prev = base_request(Scheme::Https, "example.com", "/secure");
    assert_eq!(
        RedirectSanitizer::next_request(
            &cfg,
            &prev,
            true,
            302,
            Some(b"http://example.com/insecure"),
            0,
        ),
        Err(RedirectError::HttpsToHttpRefused)
    );
}

#[test]
fn method_and_body_transitions_for_301_302_303_307_308() {
    let cfg = RedirectConfig::default();
    let make_post = || {
        let mut head = base_request(Scheme::Https, "example.com", "/submit");
        head.method = Method::Post;
        head.headers.push(
            KnownHeader::ContentLength,
            HeaderValue::from_static("11").unwrap(),
        );
        head.headers.push(
            KnownHeader::ContentType,
            HeaderValue::from_static("text/plain").unwrap(),
        );
        head.headers.push(
            KnownHeader::ContentEncoding,
            HeaderValue::from_static("gzip").unwrap(),
        );
        head.headers.push(
            KnownHeader::ContentLanguage,
            HeaderValue::from_static("en").unwrap(),
        );
        head.headers.push(
            KnownHeader::ContentLocation,
            HeaderValue::from_static("/alt").unwrap(),
        );
        head.headers.push(
            KnownHeader::TransferEncoding,
            HeaderValue::from_static("chunked").unwrap(),
        );
        head.headers.push(
            KnownHeader::Digest,
            HeaderValue::from_static("sha-256=abc").unwrap(),
        );
        head
    };

    // 303 on HEAD preserves HEAD and drops representation headers.
    let mut head_req = make_post();
    head_req.method = Method::Head;
    let RedirectOutcome::Follow {
        request, keep_body, ..
    } = RedirectSanitizer::next_request(&cfg, &head_req, false, 303, Some(b"/done"), 0)
        .expect("303 HEAD must succeed")
    else {
        panic!("expected Follow");
    };
    assert_eq!(request.method, Method::Head);
    assert!(!keep_body);
    assert!(!request.headers.contains_known(KnownHeader::ContentType));
    assert!(!request.headers.contains_known(KnownHeader::Digest));

    // 303 on POST/PUT/DELETE rewrites to GET and drops body + all representation headers,
    // even when prev_body_replayable == false.
    for method in [Method::Post, Method::Put, Method::Delete] {
        let mut req = make_post();
        req.method = method;
        let RedirectOutcome::Follow {
            request, keep_body, ..
        } = RedirectSanitizer::next_request(&cfg, &req, false, 303, Some(b"/done"), 0)
            .expect("303 must succeed")
        else {
            panic!("expected Follow");
        };
        assert_eq!(request.method, Method::Get);
        assert!(!keep_body);
        for dropped in [
            KnownHeader::ContentLength,
            KnownHeader::ContentType,
            KnownHeader::ContentEncoding,
            KnownHeader::ContentLanguage,
            KnownHeader::ContentLocation,
            KnownHeader::TransferEncoding,
            KnownHeader::Digest,
        ] {
            assert!(!request.headers.contains_known(dropped));
        }
    }

    // 301 & 302 rewrite POST -> GET and drop representation headers.
    for status in [301u16, 302] {
        let req = make_post();
        let RedirectOutcome::Follow {
            request, keep_body, ..
        } = RedirectSanitizer::next_request(&cfg, &req, false, status, Some(b"/done"), 0)
            .expect("301/302 POST -> GET must succeed")
        else {
            panic!("expected Follow");
        };
        assert_eq!(request.method, Method::Get);
        assert!(!keep_body);
        assert!(!request.headers.contains_known(KnownHeader::ContentLength));
        assert!(!request.headers.contains_known(KnownHeader::ContentType));
    }

    // 307 & 308 preserve POST + representation headers when replayable, and refuse when not.
    for status in [307u16, 308] {
        let req = make_post();
        let RedirectOutcome::Follow {
            request, keep_body, ..
        } = RedirectSanitizer::next_request(&cfg, &req, true, status, Some(b"/retry"), 0)
            .expect("307/308 replayable must succeed")
        else {
            panic!("expected Follow");
        };
        assert_eq!(request.method, Method::Post);
        assert!(keep_body);
        assert!(request.headers.contains_known(KnownHeader::ContentType));
        assert!(request.headers.contains_known(KnownHeader::ContentLength));

        assert_eq!(
            RedirectSanitizer::next_request(&cfg, &req, false, status, Some(b"/retry"), 0),
            Err(RedirectError::RequiresReplay {
                status,
                location: Piece::from_static(b"/retry"),
            })
        );
    }
}

#[test]
fn max_redirects_cap_and_non_redirect_cases() {
    let prev = base_request(Scheme::Https, "example.com", "/a");

    // max_redirects == 0 disables automatic following.
    let disabled = RedirectConfig {
        max_redirects: 0,
        ..RedirectConfig::default()
    };
    assert_eq!(
        RedirectSanitizer::next_request(&disabled, &prev, true, 302, Some(b"/b"), 0),
        Ok(RedirectOutcome::NotRedirect)
    );

    // Non-redirect status or missing Location returns NotRedirect.
    let cfg = RedirectConfig {
        max_redirects: 2,
        ..RedirectConfig::default()
    };
    assert_eq!(
        RedirectSanitizer::next_request(&cfg, &prev, true, 200, Some(b"/b"), 0),
        Ok(RedirectOutcome::NotRedirect)
    );
    assert_eq!(
        RedirectSanitizer::next_request(&cfg, &prev, true, 304, Some(b"/b"), 0),
        Ok(RedirectOutcome::NotRedirect)
    );
    assert_eq!(
        RedirectSanitizer::next_request(&cfg, &prev, true, 302, None, 0),
        Ok(RedirectOutcome::NotRedirect)
    );

    // Hitting max_redirects returns TooManyRedirects.
    assert_eq!(
        RedirectSanitizer::next_request(&cfg, &prev, true, 302, Some(b"/b"), 2),
        Err(RedirectError::TooManyRedirects { max_redirects: 2 })
    );

    // Falls back to Host header when prev_head.authority is None, and errors when both absent.
    let mut host_only =
        RequestHead::new(Method::Get, Piece::from_static(b"/x")).with_scheme(Scheme::Https);
    host_only.headers.push(
        KnownHeader::Host,
        HeaderValue::from_static("fallback.example").unwrap(),
    );
    let RedirectOutcome::Follow { request, .. } =
        RedirectSanitizer::next_request(&cfg, &host_only, true, 301, Some(b"/y"), 0)
            .expect("Host header fallback")
    else {
        panic!("expected Follow");
    };
    assert_eq!(
        request.authority.as_ref().map(Authority::as_str),
        Some("fallback.example")
    );

    let no_host =
        RequestHead::new(Method::Get, Piece::from_static(b"/x")).with_scheme(Scheme::Https);
    assert_eq!(
        RedirectSanitizer::next_request(&cfg, &no_host, true, 301, Some(b"/y"), 0),
        Err(RedirectError::MissingBaseAuthority)
    );
}
