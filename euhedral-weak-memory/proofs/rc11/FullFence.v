From Coq Require Import Arith.PeanoNat.

(* Lahav et al., PLDI 2017, sections 3.1 and 3.2.
   Event sets are unrestricted. Only the SB and RB summands of SCB are
   needed. The other summands and PSC_F can be arbitrary relations. *)
Section Wake.
Variable E : Type.
Definition rel := E -> E -> Prop.
Variables sb sw rf mo extra_scb psc_f : rel.
Variables sc fence : E -> Prop.

Inductive path (edge : rel) : rel :=
| direct : forall a b, edge a b -> path edge a b
| through : forall a b c, path edge a b -> path edge b c -> path edge a c.

Definition hb := path (fun x y => sb x y \/ sw x y).
(* For split updates the read and write are separate events. If an
   update has one event, its read cannot precede its own write. *)
Definition rb (r w : E) := r <> w /\ exists p, rf p r /\ mo p w.

Lemma split_rb (separate : forall p r q, rf p r -> ~ mo q r) r w :
  rb r w <-> exists p, rf p r /\ mo p w.
Proof.
  split.
  - intros [_ M]. exact M.
  - intros [p [R M]]. split; [intro Eq; subst; exact (separate p w p R M)|].
    exists p. auto.
Qed.

Definition scb (a b : E) := sb a b \/ rb a b \/ extra_scb a b.
Definition left_end (x a : E) :=
  sc x /\ (x = a \/ (fence x /\ hb x a)).
Definition right_end (b y : E) :=
  sc y /\ (y = b \/ (fence y /\ hb b y)).
Definition psc_base (x y : E) :=
  exists a b, left_end x a /\ scb a b /\ right_end b y.
Definition psc (x y : E) := psc_base x y \/ psc_f x y.
Definition consistent_sc := forall x, ~ path psc x x.
Hypothesis acyclic : consistent_sc.

Lemma ordered_sb x y : sc x -> sc y -> sb x y -> path psc x y.
Proof.
  intros X Y B. apply direct. left. exists x,y. unfold left_end,right_end,scb. auto.
Qed.

Lemma missed_before_fence c u f :
  sc c -> sc f -> fence f -> rb c u -> sb u f -> path psc c f.
Proof.
  intros C F K M B. apply direct. left. exists c,u.
  split; [split; auto|]. split; [right; left; exact M|].
  split; [exact F|]. right. split; [exact K|]. apply direct. auto.
Qed.

Lemma missed_after_fence f r w :
  sc f -> fence f -> sc w -> sb f r -> rb r w -> path psc f w.
Proof.
  intros F K W B M. apply direct. left. exists r,w.
  split.
  - split; [exact F|]. right. split; [exact K|]. apply direct. auto.
  - split; [right; left; exact M|]. split; auto.
Qed.

(* W is an SC store or the write half of a successful SC RMW.
   C is the SC failure read. U can be non-SC. R can be non-SC. *)
Theorem no_missed_wakeup w c u f r :
  sc w -> sc c -> sc f -> fence f ->
  sb w c -> sb u f -> sb f r -> rb c u -> ~ rb r w.
Proof.
  intros W C F K WC UF FR CU RW. apply (acyclic w).
  eapply through; [exact (ordered_sb w c W C WC)|].
  eapply through; [exact (missed_before_fence c u f C F K CU UF)|].
  exact (missed_after_fence f r w F K W FR RW).
Qed.

(* The recheck and retry occur after the fence.
   A stale retry cannot refer back across this same unlock. *)
Theorem retry_after_recheck u f c :
  sc f -> fence f -> sc c -> sb u f -> sb f c -> rb c u -> False.
Proof.
  intros F K C UF FC CU. apply (acyclic f).
  eapply through; [exact (ordered_sb f c F C FC)|].
  exact (missed_before_fence c u f C F K CU UF).
Qed.

End Wake.

(* EventKind in atomic_weak/full_fence.rs. An SC update records its write.
   The execution retains the reads-from edge of its read as well. *)
Inductive event_kind (Location : Type) :=
| Write (cell : Location) (time : nat) (is_sc : bool)
| FailedCas (cell : Location) (source : nat)
| Load (cell : Location) (source : nat)
| Fence
| Other (is_sc : bool).

Arguments Write {Location}.
Arguments FailedCas {Location}.
Arguments Load {Location}.
Arguments Fence {Location}.
Arguments Other {Location}.

Section Receipts.
Variables E Location : Type.
Variables sb sw rf mo extra_scb psc_f : rel E.
Variable kind : E -> event_kind Location.

Definition sc_event e :=
  match kind e with Write _ _ sc | Other sc => sc = true | _ => True end.
Definition sc_fence e := kind e = Fence.
Definition write_at e l t := exists sc, kind e = Write l t sc.
Definition read_at e l t := kind e = FailedCas l t \/ kind e = Load l t.

(* One execution. Locations identify allocation periods. Read timestamps
   identify actual sources, and write timestamps embed modification order. *)
Hypothesis acyclic : consistent_sc E sb sw rf mo extra_scb psc_f sc_event sc_fence.
Hypothesis read_source : forall e l t,
  read_at e l t -> exists s, rf s e /\ write_at s l t.
Hypothesis timestamp_order : forall first second location earlier later,
  write_at first location earlier -> write_at second location later ->
  earlier < later -> mo first second.

Lemma older_source_is_rb read write location earlier later :
  read_at read location earlier -> write_at write location later ->
  earlier < later -> rb E rf mo read write.
Proof.
  intros R W T. destruct (read_source _ _ _ R) as [s [edge source]].
  split.
  - intro Eq. subst write. destruct W as [sc W]. destruct R as [R|R];
      rewrite W in R; discriminate.
  - exists s. split; [exact edge|]. eapply timestamp_order; eassumption.
Qed.

Theorem recheck_timestamp w c u f r claim publication failed unlocked seen published :
  kind w = Write publication published true ->
  kind c = FailedCas claim failed ->
  kind u = Write claim unlocked false ->
  kind f = Fence ->
  kind r = Load publication seen ->
  sb w c -> sb u f -> sb f r -> failed < unlocked ->
  published <= seen.
Proof.
  intros W C U F R WC UF FR LT.
  destruct (Nat.le_gt_cases published seen) as [OK|Old]; [exact OK|].
  exfalso. apply (no_missed_wakeup E sb sw rf mo extra_scb psc_f
    sc_event sc_fence acyclic w c u f r).
  - unfold sc_event. rewrite W. reflexivity.
  - unfold sc_event. rewrite C. exact I.
  - unfold sc_event. rewrite F. exact I.
  - exact F.
  - exact WC.
  - exact UF.
  - exact FR.
  - apply (older_source_is_rb c u claim failed unlocked); [left|exists false|]; assumption.
  - apply (older_source_is_rb r w publication seen published); [right|exists true|]; assumption.
Qed.

Theorem retry_timestamp u f c claim read_time unlock_time :
  kind u = Write claim unlock_time false ->
  kind f = Fence ->
  kind c = FailedCas claim read_time ->
  sb u f -> sb f c -> unlock_time <= read_time.
Proof.
  intros U F C UF FC.
  destruct (Nat.le_gt_cases unlock_time read_time) as [OK|Old]; [exact OK|].
  exfalso. apply (retry_after_recheck E sb sw rf mo extra_scb psc_f
    sc_event sc_fence acyclic u f c).
  - unfold sc_event. rewrite F. exact I.
  - exact F.
  - unfold sc_event. rewrite C. exact I.
  - exact UF.
  - exact FC.
  - apply (older_source_is_rb c u claim read_time unlock_time); [left|exists false|]; assumption.
Qed.
End Receipts.
