// verus: proven
//! A call can identify one registration release, or conclude without a release.

#![allow(
    non_snake_case,
    reason = "the state machine macro names its module after the machine"
)]

use super::ownership::ReleaseData;
use euhedral_weak_memory::objective_tokens;
use verus_state_machines_macros::tokenized_state_machine;
use vstd::prelude::*;

verus! {

tokenized_state_machine!(ReleaseSites {
    fields {
        #[sharding(variable)]
        pub issued: nat,

        #[sharding(set)]
        pub open_sites: Set<nat>,

        #[sharding(persistent_set)]
        pub recorded: Set<(nat, Option<ReleaseData>)>,
    }

    init! {
        initialize() {
            init issued = 0;
            init open_sites = Set::empty();
            init recorded = Set::empty();
        }
    }

    transition! {
        open() {
            add open_sites += set { pre.issued };
            update issued = pre.issued + 1;
        }
    }

    transition! {
        record(site: nat, contents: Option<ReleaseData>) {
            require contents.is_some() ==> contents.unwrap().owner.is_registration() && contents.unwrap().owner.operation == site;
            remove open_sites -= set { site };
            add recorded (union)= set { (site, contents) };
        }
    }

    property! {
        agrees(a: (nat, Option<ReleaseData>), b: (nat, Option<ReleaseData>)) {
            have recorded >= set { a };
            have recorded >= set { b };
            assert a.0 == b.0 ==> a == b;
        }
    }

    property! {
        recorded_site_was_issued(site: (nat, Option<ReleaseData>)) {
            have recorded >= set { site };
            assert site.0 < pre.issued;
        }
    }

    #[invariant]
    pub fn issued_sites(&self) -> bool {
        &&& forall|site: nat| #[trigger] self.open_sites.contains(site) ==> site < self.issued
        &&& forall|entry: (nat, Option<ReleaseData>)| #[trigger] self.recorded.contains(entry)
            ==> entry.0 < self.issued && !self.open_sites.contains(entry.0)
    }

    #[invariant]
    pub fn unique_record(&self) -> bool {
        forall|a: (nat, Option<ReleaseData>), b: (nat, Option<ReleaseData>)|
            #![trigger self.recorded.contains(a), self.recorded.contains(b)]
            self.recorded.contains(a) && self.recorded.contains(b) && a.0 == b.0 ==> a == b
    }

    #[inductive(initialize)]
    fn initialize_inductive(post: Self) {}

    #[inductive(open)]
    fn open_inductive(pre: Self, post: Self) {}

    #[inductive(record)]
    fn record_inductive(pre: Self, post: Self, site: nat, contents: Option<ReleaseData>) {}
});

objective_tokens!(ReleaseSites { issued, open_sites, recorded });

pub type RecordedSite = ReleaseSites::recorded;
pub type ReleaseRegistry = ReleaseSites::Instance;

pub tracked struct ReleaseSite {
    pub tracked instance: ReleaseSites::Instance,
    pub tracked site: ReleaseSites::open_sites,
}

impl ReleaseSite {
    pub open spec fn wf(&self) -> bool {
        self.instance.id() == self.site.instance_id()
    }

    pub proof fn conclude(tracked self, data: Option<ReleaseData>) -> (tracked recorded: RecordedSite)
        requires
            self.wf(),
            data.is_some() ==> data.unwrap().owner.is_registration() && data.unwrap().owner.operation == self.site.element(),
        ensures
            recorded.instance_id() == self.instance.id(),
            recorded.element() == (self.site.element(), data),
    {
        self.instance.record(self.site.element(), data, self.site)
    }
}

} // verus!
