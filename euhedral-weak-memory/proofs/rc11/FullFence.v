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
Definition rb (r w : E) := exists p, rf p r /\ mo p w.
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

(* Project timestamps only within one execution and allocation period. *)
Variable Location : Type.
Variable write_at : E -> Location -> nat -> Prop.
Hypothesis timestamp_order : forall first second location earlier later,
  write_at first location earlier -> write_at second location later ->
  earlier < later -> mo first second.

Lemma older_source_is_rb source read write location earlier later :
  rf source read -> write_at source location earlier -> write_at write location later ->
  earlier < later -> rb read write.
Proof.
  intros R S W T. exists source. split; [exact R|].
  eapply timestamp_order; eassumption.
Qed.

Theorem recheck_timestamp w c u f r cs rs claim publication failed unlocked seen published :
  sc w -> sc c -> sc f -> fence f ->
  sb w c -> sb u f -> sb f r ->
  rf cs c -> write_at cs claim failed -> write_at u claim unlocked -> failed < unlocked ->
  rf rs r -> write_at rs publication seen -> write_at w publication published ->
  published <= seen.
Proof.
  intros W C F K WC UF FR CS FT UT LT RS ST WT.
  destruct (Nat.le_gt_cases published seen) as [OK|Old]; [exact OK|].
  exfalso. eapply (no_missed_wakeup w c u f r); try eassumption.
  - eapply older_source_is_rb; eassumption.
  - eapply older_source_is_rb; eassumption.
Qed.

Theorem retry_timestamp u f c source claim read_time unlock_time :
  sc f -> fence f -> sc c -> sb u f -> sb f c ->
  rf source c -> write_at source claim read_time -> write_at u claim unlock_time ->
  unlock_time <= read_time.
Proof.
  intros F K C UF FC R RT UT.
  destruct (Nat.le_gt_cases unlock_time read_time) as [OK|Old]; [exact OK|].
  exfalso. eapply (retry_after_recheck u f c); try eassumption.
  eapply older_source_is_rb; eassumption.
Qed.
End Wake.

Print Assumptions recheck_timestamp.
Print Assumptions retry_timestamp.
