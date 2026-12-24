From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_vec3 (a b c : R) : Vec :=
  fun (i : nat) =>
    match i with
    | 0 => a
    | 1 => b
    | 2 => c
    | _ => 0
    end.

Definition Step04_mat3 (k11 k12 k13 k22 k23 k33 : R) : Mat :=
  fun (i j : nat) =>
    match i, j with
    | 0, 0 => k11
    | 0, 1 => k12
    | 0, 2 => k13
    | 1, 0 => k12
    | 1, 1 => k22
    | 1, 2 => k23
    | 2, 0 => k13
    | 2, 1 => k23
    | 2, 2 => k33
    | _, _ => 0
    end.

Theorem step04_local_blocks :
  forall (D Kdim : nat)
         (L_mat Kmat : Mat)
         (J A B w_R : Vec)
         (J1 J2 J3 k11 k12 k13 k22 k23 k33 : R),
    (forall i : nat, (i < D)%nat -> w_R i = 0) ->
    (forall i j : nat,
       (i < D)%nat -> (j < D)%nat -> Kmat i j = Kmat j i) ->
    (
      - (1 / 2) * sumN Kdim (fun k =>
          (sumN D (fun i => L_mat i k * J i)) ^ 2)
      =
      - (1 / 2) * quad_form D (mat_mul_gram D Kdim L_mat) J
    ) /\
    (
      dot D A (fun i => sumN D (fun j => Kmat i j * B j))
      =
      dot D B (fun i => sumN D (fun j => Kmat i j * A j))
    ) /\
    (
      - (1 / 2) *
        dot 3 (Step04_vec3 J1 J2 J3)
          (fun i => sumN 3 (fun j =>
             Step04_mat3 k11 k12 k13 k22 k23 k33 i j *
             Step04_vec3 J1 J2 J3 j))
      =
      - (1 / 2) *
        (k11 * J1 * J1 + 2 * k12 * J1 * J2 + 2 * k13 * J1 * J3 +
         k22 * J2 * J2 + 2 * k23 * J2 * J3 + k33 * J3 * J3)
    ) /\
    (
      dot D w_R J = 0
    ).
Proof.
  intros D Kdim L_mat Kmat J A B w_R J1 J2 J3
         k11 k12 k13 k22 k23 k33 Hw HK.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold dot.
    assert (Hexp :
      sumN D (fun i => A i * sumN D (fun j => Kmat i j * B j)) =
      sumN D (fun i => sumN D (fun j => A i * Kmat i j * B j))).
    { apply sumN_ext. intros i Hi.
      rewrite <- sumN_scale_l.
      apply sumN_ext. intros j Hj.
      ring. }
    rewrite Hexp.
    assert (Hcomm :
      sumN D (fun i => sumN D (fun j => A i * Kmat i j * B j)) =
      sumN D (fun j => sumN D (fun i => A i * Kmat i j * B j))).
    { apply sumN_comm. }
    rewrite Hcomm.
    assert (Hsym :
      sumN D (fun j => sumN D (fun i => A i * Kmat i j * B j)) =
      sumN D (fun j => sumN D (fun i => B j * Kmat j i * A i))).
    { apply sumN_ext. intros j Hj.
      apply sumN_ext. intros i Hi.
      rewrite (HK i j Hi Hj).
      ring. }
    rewrite Hsym.
    apply sumN_ext. intros j Hj.
    symmetry.
    rewrite <- sumN_scale_l.
    apply sumN_ext. intros i Hi.
    ring.
  - assert (Hbil :
      dot 3 (Step04_vec3 J1 J2 J3)
        (fun i => sumN 3 (fun j =>
           Step04_mat3 k11 k12 k13 k22 k23 k33 i j *
           Step04_vec3 J1 J2 J3 j))
      =
      k11 * J1 * J1 + 2 * k12 * J1 * J2 + 2 * k13 * J1 * J3 +
      k22 * J2 * J2 + 2 * k23 * J2 * J3 + k33 * J3 * J3).
    { unfold dot, Step04_vec3, Step04_mat3.
      simpl.
      ring. }
    rewrite Hbil.
    reflexivity.
  - unfold dot.
    assert (Hz :
      sumN D (fun i => w_R i * J i) =
      sumN D (fun _ => 0)).
    { apply sumN_ext. intros i Hi.
      rewrite (Hw i Hi).
      ring. }
    rewrite Hz.
    apply sumN_zero.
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

Theorem v0215_step04_gaussian_bilinear_expansion :
  (forall (Pphi Ppsi N M A C : nat) (Lphi Lpsi Jphi Jpsi : Mat),
    exp (step04_cfLog Pphi N A Lphi Jphi) * exp (step04_cfLog Ppsi M C Lpsi Jpsi) =
    exp (- (1/2) * (step04_contract Pphi N (mat_mul_gram Pphi A Lphi) Jphi +
                    step04_contract Ppsi M (mat_mul_gram Ppsi C Lpsi) Jpsi))) /\
  (forall (P Rk p q : nat) (L : Mat) (x : Vec),
    (forall s, L s 0%nat = 1) -> (forall s, L s 1%nat = x s) ->
    mat_mul_gram P (S (S Rk)) L p q =
      1 + x p * x q + sumN Rk (fun k => L p (S (S k)) * L q (S (S k)))) /\
  (forall (D Kdim : nat)
         (L_mat Kmat : Mat)
         (J A B w_R : Vec)
         (J1 J2 J3 k11 k12 k13 k22 k23 k33 : R),
    (forall i : nat, (i < D)%nat -> w_R i = 0) ->
    (forall i j : nat,
       (i < D)%nat -> (j < D)%nat -> Kmat i j = Kmat j i) ->
    (
      - (1 / 2) * sumN Kdim (fun k =>
          (sumN D (fun i => L_mat i k * J i)) ^ 2)
      =
      - (1 / 2) * quad_form D (mat_mul_gram D Kdim L_mat) J
    ) /\
    (
      dot D A (fun i => sumN D (fun j => Kmat i j * B j))
      =
      dot D B (fun i => sumN D (fun j => Kmat i j * A j))
    ) /\
    (
      - (1 / 2) *
        dot 3 (Step04_vec3 J1 J2 J3)
          (fun i => sumN 3 (fun j =>
             Step04_mat3 k11 k12 k13 k22 k23 k33 i j *
             Step04_vec3 J1 J2 J3 j))
      =
      - (1 / 2) *
        (k11 * J1 * J1 + 2 * k12 * J1 * J2 + 2 * k13 * J1 * J3 +
         k22 * J2 * J2 + 2 * k23 * J2 * J3 + k33 * J3 * J3)
    ) /\
    (
      dot D w_R J = 0
    )).
Proof.
  split.
  - intros. rewrite <- exp_plus, !step04_role. f_equal. ring.
  - split.
    + exact step04_leading.
    + exact (@step04_local_blocks).
Qed.
