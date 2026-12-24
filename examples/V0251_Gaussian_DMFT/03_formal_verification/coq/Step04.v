From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_gram (Q : nat) (L : nat -> nat -> R) (s t : nat) : R :=
  dot Q (fun k => L k s) (fun k => L k t).

Definition step04_quad (Q Ns : nat) (L : nat -> nat -> R) (A : nat -> R) : R :=
  sumN Ns (fun s => sumN Ns (fun t =>
    step04_gram Q L s t * (A s * A t))).

Definition step04_proj (Q Ns : nat) (L : nat -> nat -> R) (A : nat -> R) : R :=
  sumN Q (fun k => (dot Ns (fun s => L k s) A) ^ 2).

Definition step04_bilinear_compact (D : nat) (K : nat -> nat -> R) (J : nat -> R) : R :=
  dot D (fun i => dot D (fun j => K i j) J) J.

Definition step04_bilinear_expanded (D : nat) (K : nat -> nat -> R) (J : nat -> R) : R :=
  sumN D (fun i => sumN D (fun j => K i j * J i * J j)).

Lemma step04_sumN_mul_sumN :
  forall (n : nat) (f g : nat -> R),
    (sumN n f) * (sumN n g) =
    sumN n (fun i => sumN n (fun j => f i * g j)).
Proof.
  intros n f g.
  transitivity (sumN n (fun i => f i * sumN n g)).
  - symmetry. apply sumN_scale_r.
  - apply sumN_ext. intros i Hi.
    symmetry. apply sumN_scale_l.
Qed.

Lemma step04_quad_eq_proj :
  forall (Q Ns : nat) (L : nat -> nat -> R) (A : nat -> R),
    step04_quad Q Ns L A = step04_proj Q Ns L A.
Proof.
  intros Q Ns L A.
  unfold step04_quad, step04_proj, step04_gram, dot.
  transitivity
    (sumN Ns (fun s => sumN Ns (fun t => sumN Q (fun k =>
       (L k s * A s) * (L k t * A t))))).
  { apply sumN_ext. intros s Hs.
    apply sumN_ext. intros t Ht.
    rewrite <- (sumN_scale_r Q (A s * A t) (fun k => L k s * L k t)).
    apply sumN_ext. intros k Hk.
    ring. }
  transitivity
    (sumN Ns (fun s => sumN Q (fun k => sumN Ns (fun t =>
       (L k s * A s) * (L k t * A t))))).
  { apply sumN_ext. intros s Hs.
    apply (sumN_comm Ns Q (fun t k => (L k s * A s) * (L k t * A t))). }
  transitivity
    (sumN Q (fun k => sumN Ns (fun s => sumN Ns (fun t =>
       (L k s * A s) * (L k t * A t))))).
  { apply (sumN_comm Ns Q (fun s k => sumN Ns (fun t =>
       (L k s * A s) * (L k t * A t)))). }
  apply sumN_ext. intros k Hk.
  assert (Hsq :
    (sumN Ns (fun s => L k s * A s)) ^ 2 =
    (sumN Ns (fun s => L k s * A s)) *
    (sumN Ns (fun s => L k s * A s))) by ring.
  rewrite Hsq.
  symmetry.
  apply step04_sumN_mul_sumN.
Qed.

Theorem step04_local_blocks :
  forall (Qphi Nsphi Qpsi Nspsi D : nat)
         (Lphi Lpsi : nat -> nat -> R)
         (Aphi Apsi J : nat -> R)
         (K : nat -> nat -> R),
    exp (- (1 / 2) * (step04_quad Qphi Nsphi Lphi Aphi +
                       step04_quad Qpsi Nspsi Lpsi Apsi))
      = exp (- (1 / 2) * (step04_proj Qphi Nsphi Lphi Aphi +
                           step04_proj Qpsi Nspsi Lpsi Apsi)) /\
    step04_bilinear_compact D K J = step04_bilinear_expanded D K J.
Proof.
  intros Qphi Nsphi Qpsi Nspsi D Lphi Lpsi Aphi Apsi J K.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply f_equal.
    rewrite (step04_quad_eq_proj Qphi Nsphi Lphi Aphi).
    rewrite (step04_quad_eq_proj Qpsi Nspsi Lpsi Apsi).
    reflexivity.
  - unfold step04_bilinear_compact, step04_bilinear_expanded, dot.
    apply sumN_ext. intros i Hi.
    rewrite <- (sumN_scale_r D (J i) (fun j => K i j * J j)).
    apply sumN_ext. intros j Hj.
    ring.
Qed.

(* For fixed real Step03 currents, p enumerates all visited state slots.
   Standard normal factors contribute -t^2/2 to the log characteristic
   function. K is the Gram of the normalized rows L for one role.
   Shared state slots can have identical rows. *)
Definition step04_cfLog (P W Rk : nat) (L J : Mat) : R :=
  sumN W (fun i => - (1/2) *
    sumN Rk (fun k => (sumN P (fun p => L p k * J p i))^2)).

Definition step04_contract (P W : nat) (K J : Mat) : R :=
  sumN P (fun p => sumN P (fun q => K p q * dot W (J p) (J q))).

Lemma step04_role (P W Rk : nat) (L J : Mat) :
  step04_cfLog P W Rk L J = - (1/2) * step04_contract P W (mat_mul_gram P Rk L) J.
Proof.
  unfold step04_cfLog.
  transitivity (sumN W (fun i =>
    - (1/2) * quad_form P (mat_mul_gram P Rk L) (fun p => J p i))).
  - apply sumN_ext. intros i _.
    exact (eq08_gaussian_factor_quadratic_identity P Rk L (fun p => J p i)).
  - rewrite sumN_scale_l. f_equal.
    unfold quad_form, step04_contract. rewrite sumN_comm.
    apply sumN_ext. intros p _. rewrite sumN_comm.
    apply sumN_ext. intros q _. unfold dot. rewrite <- sumN_scale_l.
    apply sumN_ext. intros i _. ring.
Qed.

(* Deterministic columns 1 and x come first, followed by the already
   normalized residual table. No state-delta replacement is made. *)
Lemma step04_leading (P Rk p q : nat) (L : Mat) (x : Vec)
    (one : forall s, L s 0%nat = 1) (coord : forall s, L s 1%nat = x s) :
  mat_mul_gram P (S (S Rk)) L p q =
    1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k))).
Proof.
  unfold mat_mul_gram. induction Rk as [|k ih].
  - cbn [sumN]. rewrite !one, !coord. ring.
  - change (sumN (S (S k)) (fun j => L p j * L q j) +
             L p (S (S k)) * L q (S (S k)) =
             1 + x p * x q + (sumN k (fun j => L p (S (S j)) * L q (S (S j))) +
             L p (S (S k)) * L q (S (S k)))).
    rewrite ih. ring.
Qed.

Theorem v0251_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (Qphi Nsphi Qpsi Nspsi D : nat)
         (Lphi Lpsi : nat -> nat -> R)
         (Aphi Apsi J : nat -> R)
         (K : nat -> nat -> R),
    exp (- (1 / 2) * (step04_quad Qphi Nsphi Lphi Aphi +
                       step04_quad Qpsi Nspsi Lpsi Apsi))
      = exp (- (1 / 2) * (step04_proj Qphi Nsphi Lphi Aphi +
                           step04_proj Qpsi Nspsi Lpsi Apsi)) /\
    step04_bilinear_compact D K J = step04_bilinear_expanded D K J).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
