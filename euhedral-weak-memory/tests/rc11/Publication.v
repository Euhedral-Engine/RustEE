From Coq Require Import Lia.
Require Import FullFence.

(* The publisher swaps a flag and loses its claim. The holder unlocks,
   fences, rechecks the flag and retries after a third thread claims.
   The initial claim is held. Cell histories start at timestamp zero. *)
Inductive cell := Flag | Claim.
Inductive action :=
| InitialFlag | InitialClaim | ReadFlag | Publish | Miss
| Unlock | Barrier | Recheck | ReadClaim | Reclaim | Retry.

Definition rank e :=
  match e with
  | InitialFlag => 0 | InitialClaim => 1 | ReadFlag => 2
  | Publish => 3 | Miss => 4 | Unlock => 5 | Barrier => 6
  | Recheck => 7 | ReadClaim => 8 | Reclaim => 9 | Retry => 10
  end.
Definition thread e :=
  match e with
  | InitialFlag | InitialClaim => 0
  | ReadFlag | Publish | Miss => 1
  | Unlock | Barrier | Recheck | Retry => 2
  | ReadClaim | Reclaim => 3
  end.
Definition sb x y :=
  rank x < rank y /\ (thread x = thread y \/ (thread x = 0 /\ thread y <> 0)).
Definition mo x y :=
  match y with
  | Publish => x = InitialFlag
  | Unlock => x = InitialClaim
  | Reclaim => x = InitialClaim \/ x = Unlock
  | _ => False
  end.

Section Execution.
(* Split RC11 updates read at ReadFlag and write at Publish. For the
   single-event convention, Publish itself also reads InitialFlag. *)
Variables combined stale_flag stale_claim : bool.

Definition label e : event_kind cell :=
  match e with
  | InitialFlag => Write Flag 0 false
  | InitialClaim => Write Claim 0 false
  | ReadFlag => Load Flag 0
  | Publish => Write Flag 1 true
  | Miss => FailedCas Claim 0
  | Unlock => Write Claim 1 false
  | Barrier => Fence
  | Recheck => Load Flag (if stale_flag then 0 else 1)
  | ReadClaim => Load Claim 1
  | Reclaim => Write Claim 2 true
  | Retry => FailedCas Claim (if stale_claim then 0 else 2)
  end.

Definition rf x y :=
  match y with
  | ReadFlag => x = InitialFlag
  | Publish => combined = true /\ x = InitialFlag
  | Miss => x = InitialClaim
  | Recheck => x = (if stale_flag then InitialFlag else Publish)
  | ReadClaim => x = Unlock
  | Retry => x = (if stale_claim then InitialClaim else Reclaim)
  | _ => False
  end.
Definition sw x y :=
  (stale_flag = false /\ x = Publish /\ y = Recheck) \/
  (x = Unlock /\ y = ReadClaim) \/
  (stale_claim = false /\ (x = Unlock \/ x = Reclaim) /\ y = Retry).

(* Include all HB edges, a superset of both additional HB summands of SCB.
   Extended coherence includes the actual reads of both updates. *)
Definition happens := hb action sb sw.
Definition extra x y := mo x y \/ happens x y.
Definition coherence := path action (fun x y => rf x y \/ mo x y \/ rb action rf mo x y).
Definition fences x y :=
  x = Barrier /\ y = Barrier /\
  (happens x y \/ exists a b, happens x a /\ coherence a b /\ happens b y).
Definition admissible := consistent_sc action sb sw rf mo extra fences
  (sc_event action cell label) (sc_fence action cell label).

Lemma source e l t :
  read_at action cell label e l t ->
  exists s, rf s e /\ write_at action cell label s l t.
Proof.
  destruct e; intros [H|H]; simpl in H; try discriminate; inversion H; subst;
    unfold write_at; simpl.
  - exists InitialFlag. split; [reflexivity|exists false; reflexivity].
  - exists InitialClaim. split; [reflexivity|exists false; reflexivity].
  - destruct stale_flag.
    + exists InitialFlag. split; [reflexivity|exists false; reflexivity].
    + exists Publish. split; [reflexivity|exists true; reflexivity].
  - exists Unlock. split; [reflexivity|exists false; reflexivity].
  - destruct stale_claim.
    + exists InitialClaim. split; [reflexivity|exists false; reflexivity].
    + exists Reclaim. split; [reflexivity|exists true; reflexivity].
Qed.

Lemma timestamps x y l i j :
  write_at action cell label x l i -> write_at action cell label y l j ->
  i < j -> mo x y.
Proof.
  intros [a X] [b Y] T. destruct x; simpl in X; try discriminate; inversion X; subst;
    destruct y; simpl in Y; try discriminate; inversion Y; subst; simpl; auto; lia.
Qed.

Lemma check_bound :
  admissible -> 1 <= (if stale_flag then 0 else 1).
Proof.
  intro OK. apply (recheck_timestamp action cell sb sw rf mo extra fences label
    OK source timestamps Publish Miss Unlock Barrier Recheck Claim Flag 0 1);
    try reflexivity; unfold sb; simpl; intuition lia.
Qed.

Lemma retry_bound :
  admissible -> 1 <= (if stale_claim then 0 else 2).
Proof.
  intro OK. apply (retry_timestamp action cell sb sw rf mo extra fences label
    OK source timestamps Unlock Barrier Retry Claim); try reflexivity; unfold sb; simpl; intuition lia.
Qed.
End Execution.

Example split_update_edges r w :
  rb action (rf false false false) mo r w <->
  exists p, rf false false false p r /\ mo p w.
Proof.
  apply split_rb. intros p a q.
  destruct a; simpl; intuition discriminate.
Qed.

Example combined_update_reads_its_predecessor :
  rf true false false InitialFlag Publish /\ mo InitialFlag Publish /\
  ~ rb action (rf true false false) mo Publish Publish.
Proof.
  split; [split; reflexivity|]. split; [reflexivity|].
  intros [distinct _]. apply distinct. reflexivity.
Qed.

Section Publication.
Variable combined : bool.
Local Notation reads := (rf combined false false).
Local Notation sync := (sw false false).

Lemma happens_forward x y : happens false false x y -> rank x < rank y.
Proof.
  intro H. induction H.
  - destruct H as [[L _]|S]; [exact L|].
    unfold sw in S. destruct S as [[_ [-> ->]]|[[-> ->]|[_ [[-> | ->] ->]]]]; simpl; auto; lia.
  - lia.
Qed.

Lemma reads_forward x y : reads x y -> rank x < rank y.
Proof.
  destruct y; simpl; intros H; try contradiction; try (rewrite H; simpl; lia).
  destruct H as [_ ->]. simpl. lia.
Qed.

Lemma order_forward x y : mo x y -> rank x < rank y.
Proof.
  destruct y; simpl; intros H; try contradiction; try (rewrite H; simpl; lia).
  destruct H as [-> | ->]; simpl; lia.
Qed.

Lemma rb_forward x y : rb action reads mo x y -> rank x < rank y.
Proof.
  intros [N [p [R M]]].
  destruct x; simpl in R; try contradiction;
    try match type of R with _ /\ _ => destruct R as [_ R] end; subst p;
    destruct y; simpl in M; try contradiction; simpl; intuition (congruence || lia).
Qed.

Lemma coherence_forward x y : coherence combined false false x y -> rank x < rank y.
Proof.
  intro H. induction H.
  - destruct H as [R|[M|B]]; auto using reads_forward, order_forward, rb_forward.
  - lia.
Qed.

Lemma psc_forward x y :
  psc action sb sync reads mo (extra false false) (fences combined false false)
    (sc_event action cell (label false false)) (sc_fence action cell (label false false))
    x y -> rank x < rank y.
Proof.
  intros [[a [b [[_ L] [B [_ R]]]]] | [_ [_ F]]].
  - assert (rank x <= rank a) as Left by (destruct L as [-> | [_ H]]; [lia|apply happens_forward in H; lia]).
    assert (rank b <= rank y) as Right by (destruct R as [-> | [_ H]]; [lia|apply happens_forward in H; lia]).
    assert (rank a < rank b).
    { destruct B as [[S _]|[M|[O|H]]]; auto using rb_forward, order_forward, happens_forward. }
    lia.
  - destruct F as [H|[a [b [A [B C]]]]].
    + apply happens_forward. exact H.
    + apply happens_forward in A. apply coherence_forward in B. apply happens_forward in C. lia.
Qed.

Theorem published_flag_and_new_claim_are_admissible : admissible combined false false.
Proof.
  assert (forall x y, path action
    (psc action sb sync reads mo (extra false false) (fences combined false false)
     (sc_event action cell (label false false)) (sc_fence action cell (label false false)))
    x y -> rank x < rank y) as forward.
  { intros x y H. induction H; [apply psc_forward; assumption|lia]. }
  intros x cycle. apply forward in cycle. lia.
Qed.

Example recheck_cannot_miss : ~ admissible combined true false.
Proof. intro H. pose proof (check_bound combined true false H). simpl in *. lia. Qed.

Example retry_cannot_read_before_unlock : ~ admissible combined false true.
Proof. intro H. pose proof (retry_bound combined false true H). simpl in *. lia. Qed.
End Publication.
