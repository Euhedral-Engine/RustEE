use std::time::Duration;

use crate::message::{
    HeaderList, HeaderName, HeaderValue, KnownHeader, Method, RequestHead, RetryAfter,
};
use crate::piece::Piece;

use super::{
    DEFAULT_MAX_RETRY_DRAIN_BYTES, NoRetryPolicy, RetryAction, RetryCallStage, RetryContext,
    RetryDecision, RetryPolicy, RetryTrigger, TransportFailure, evaluate_retry,
    is_idempotent_method, parse_retry_after_header, replace_headers, should_drain_h1_for_retry,
};

fn sample_request() -> RequestHead {
    let mut req = RequestHead::new(Method::Get, Piece::from_static(b"/v1/items"));
    req.headers.push(
        KnownHeader::Authorization,
        HeaderValue::from_static("Bearer old-token").unwrap(),
    );
    req.headers.push(
        KnownHeader::Authorization,
        HeaderValue::from_static("Bearer stale-extra").unwrap(),
    );
    req.headers.push(
        KnownHeader::Accept,
        HeaderValue::from_static("application/json").unwrap(),
    );
    req
}

struct RefreshAuthPolicy {
    delay: Duration,
}

impl RetryPolicy for RefreshAuthPolicy {
    fn decide(&self, ctx: &RetryContext<'_>) -> RetryDecision {
        match ctx.trigger {
            RetryTrigger::Response { status: 401, .. } if ctx.attempt == 1 => {
                let mut updates = HeaderList::new();
                updates.push(
                    KnownHeader::Authorization,
                    HeaderValue::from_static("Bearer fresh-token")
                        .unwrap()
                        .with_sensitive(true),
                );
                RetryDecision::Retry {
                    delay: self.delay,
                    header_updates: Some(updates),
                }
            }
            _ => RetryDecision::DoNotRetry,
        }
    }
}

struct AlwaysRetryPolicy {
    delay: Duration,
}

impl RetryPolicy for AlwaysRetryPolicy {
    fn decide(&self, _ctx: &RetryContext<'_>) -> RetryDecision {
        let mut updates = HeaderList::new();
        updates.push(
            KnownHeader::Authorization,
            HeaderValue::from_static("Bearer should-not-apply").unwrap(),
        );
        RetryDecision::Retry {
            delay: self.delay,
            header_updates: Some(updates),
        }
    }
}

#[test]
fn retry_call_stage_discriminants_and_idempotency_helpers() {
    for raw in 0..RetryCallStage::COUNT as u8 {
        let v = RetryCallStage::from_u8(raw).expect("valid discriminant");
        assert_eq!(v as u8, raw);
    }
    assert_eq!(RetryCallStage::from_u8(RetryCallStage::COUNT as u8), None);

    for m in [
        Method::Get,
        Method::Head,
        Method::Put,
        Method::Delete,
        Method::Options,
        Method::Trace,
    ] {
        assert!(is_idempotent_method(&m));
    }
    for m in [Method::Post, Method::Patch, Method::Connect] {
        assert!(!is_idempotent_method(&m));
    }

    let mut resp_headers = HeaderList::new();
    resp_headers.push(
        KnownHeader::RetryAfter,
        HeaderValue::from_static("15").unwrap(),
    );
    assert_eq!(
        parse_retry_after_header(&resp_headers),
        Some(RetryAfter::DelaySeconds(15))
    );
}

#[test]
fn no_retry_policy_never_retries_or_mutates_request() {
    let mut req = sample_request();
    let original = req.clone();
    let resp_headers = HeaderList::new();
    let ctx = RetryContext {
        attempt: 1,
        elapsed: Duration::from_millis(10),
        remaining_deadline: Some(Duration::from_secs(5)),
        method: &Method::Get,
        is_idempotent_method: true,
        body_replayable: true,
        bytes_committed_to_wire: true,
        trigger: RetryTrigger::Response {
            status: 503,
            retry_after: Some(RetryAfter::DelaySeconds(1)),
            headers: &resp_headers,
        },
    };

    assert_eq!(
        evaluate_retry(&NoRetryPolicy, &ctx, &mut req),
        RetryAction::DoNotRetry
    );
    assert_eq!(req, original);
}

#[test]
fn custom_policy_header_updates_replace_without_duplicating_credentials() {
    let mut req = sample_request();
    let resp_headers = HeaderList::new();
    let ctx = RetryContext {
        attempt: 1,
        elapsed: Duration::from_millis(20),
        remaining_deadline: Some(Duration::from_secs(5)),
        method: &Method::Get,
        is_idempotent_method: true,
        body_replayable: true,
        bytes_committed_to_wire: true,
        trigger: RetryTrigger::Response {
            status: 401,
            retry_after: None,
            headers: &resp_headers,
        },
    };

    let policy = RefreshAuthPolicy {
        delay: Duration::from_millis(250),
    };
    assert_eq!(
        evaluate_retry(&policy, &ctx, &mut req),
        RetryAction::Retry {
            delay: Duration::from_millis(250),
        }
    );

    let auth_values: Vec<&str> = req
        .headers
        .get_all_known(KnownHeader::Authorization)
        .map(HeaderValue::as_str)
        .collect();
    assert_eq!(auth_values, vec!["Bearer fresh-token"]);
    assert!(
        req.headers
            .get_known(KnownHeader::Authorization)
            .unwrap()
            .is_sensitive()
    );
    assert_eq!(
        req.headers
            .get_known(KnownHeader::Accept)
            .map(HeaderValue::as_str),
        Some("application/json")
    );

    // Multi-valued updates for the same header name preserve all values in the new set.
    let mut multi_updates = HeaderList::new();
    let tag = HeaderName::from_static("x-tag").unwrap();
    multi_updates.push(tag.clone(), HeaderValue::from_static("one").unwrap());
    multi_updates.push(tag.clone(), HeaderValue::from_static("two").unwrap());
    req.headers
        .push(tag.clone(), HeaderValue::from_static("old").unwrap());
    replace_headers(&mut req.headers, multi_updates);
    let tags: Vec<&str> = req.headers.get_all(&tag).map(HeaderValue::as_str).collect();
    assert_eq!(tags, vec!["one", "two"]);
}

#[test]
fn non_replayable_body_structurally_refuses_retry_even_when_policy_asks() {
    let mut req = sample_request();
    let original = req.clone();
    let err = TransportFailure::GoAwayUnprocessed;
    let ctx = RetryContext {
        attempt: 1,
        elapsed: Duration::from_millis(5),
        remaining_deadline: Some(Duration::from_secs(10)),
        method: &Method::Post,
        is_idempotent_method: false,
        body_replayable: false,
        bytes_committed_to_wire: true,
        trigger: RetryTrigger::Transport {
            stage: RetryCallStage::SendBody,
            guaranteed_unprocessed: true,
            error: &err,
        },
    };

    let policy = AlwaysRetryPolicy {
        delay: Duration::ZERO,
    };
    assert_eq!(
        evaluate_retry(&policy, &ctx, &mut req),
        RetryAction::RefusedNotReplayable
    );
    // Refusal contract: request must remain completely untouched.
    assert_eq!(req, original);
}

#[test]
fn deadline_guard_refuses_when_delay_meets_or_exceeds_remaining_deadline() {
    let mut req = sample_request();
    let original = req.clone();
    let resp_headers = HeaderList::new();
    let ctx = RetryContext {
        attempt: 1,
        elapsed: Duration::from_secs(2),
        remaining_deadline: Some(Duration::from_millis(500)),
        method: &Method::Get,
        is_idempotent_method: true,
        body_replayable: true,
        bytes_committed_to_wire: true,
        trigger: RetryTrigger::Response {
            status: 503,
            retry_after: None,
            headers: &resp_headers,
        },
    };

    // delay == remaining_deadline -> DeadlineExceeded.
    assert_eq!(
        evaluate_retry(
            &AlwaysRetryPolicy {
                delay: Duration::from_millis(500),
            },
            &ctx,
            &mut req,
        ),
        RetryAction::DeadlineExceeded
    );
    assert_eq!(req, original);

    // delay > remaining_deadline -> DeadlineExceeded.
    assert_eq!(
        evaluate_retry(
            &AlwaysRetryPolicy {
                delay: Duration::from_millis(501),
            },
            &ctx,
            &mut req,
        ),
        RetryAction::DeadlineExceeded
    );
    assert_eq!(req, original);

    // delay < remaining_deadline -> Retry allowed.
    assert_eq!(
        evaluate_retry(
            &AlwaysRetryPolicy {
                delay: Duration::from_millis(499),
            },
            &ctx,
            &mut req,
        ),
        RetryAction::Retry {
            delay: Duration::from_millis(499),
        }
    );
}

#[test]
fn h1_retry_drain_decision_enforces_byte_boundary() {
    assert_eq!(DEFAULT_MAX_RETRY_DRAIN_BYTES, 65_536);
    assert!(should_drain_h1_for_retry(
        Some(0),
        DEFAULT_MAX_RETRY_DRAIN_BYTES
    ));
    assert!(should_drain_h1_for_retry(
        Some(DEFAULT_MAX_RETRY_DRAIN_BYTES),
        DEFAULT_MAX_RETRY_DRAIN_BYTES
    ));
    assert!(!should_drain_h1_for_retry(
        Some(DEFAULT_MAX_RETRY_DRAIN_BYTES + 1),
        DEFAULT_MAX_RETRY_DRAIN_BYTES
    ));
    assert!(!should_drain_h1_for_retry(
        None,
        DEFAULT_MAX_RETRY_DRAIN_BYTES
    ));
    assert!(should_drain_h1_for_retry(Some(0), 0));
    assert!(!should_drain_h1_for_retry(Some(1), 0));
}

#[test]
fn evaluate_retry_accepts_dyn_retry_policy() {
    let mut req = sample_request();
    let resp_headers = HeaderList::new();
    let ctx = RetryContext {
        attempt: 1,
        elapsed: Duration::from_millis(15),
        remaining_deadline: Some(Duration::from_secs(2)),
        method: &Method::Get,
        is_idempotent_method: true,
        body_replayable: true,
        bytes_committed_to_wire: true,
        trigger: RetryTrigger::Response {
            status: 401,
            retry_after: None,
            headers: &resp_headers,
        },
    };

    let no_retry: &dyn RetryPolicy = &NoRetryPolicy;
    assert_eq!(
        evaluate_retry(no_retry, &ctx, &mut req),
        RetryAction::DoNotRetry
    );

    let refresh_concrete = RefreshAuthPolicy {
        delay: Duration::from_millis(50),
    };
    let refresh: &dyn RetryPolicy = &refresh_concrete;
    assert_eq!(
        evaluate_retry(refresh, &ctx, &mut req),
        RetryAction::Retry {
            delay: Duration::from_millis(50),
        }
    );
    assert_eq!(
        req.headers
            .get_known(KnownHeader::Authorization)
            .map(HeaderValue::as_str),
        Some("Bearer fresh-token")
    );
}
