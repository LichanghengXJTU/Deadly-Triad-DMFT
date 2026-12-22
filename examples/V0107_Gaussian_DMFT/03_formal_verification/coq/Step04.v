From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_j4 (p : Param4) : Vec :=
  fun i : nat =>
    match i with
    | O => p4_w p O
    | S O => p4_pi p O
    | S (S O) => p4_mu p O
    | S (S (S O)) => p4_aux p O
    | _ => 0%R
    end.

Definition Step04_dot_bilinear (K : Mat) (p : Param4) : R :=
  dot 4%nat (Step04_j4 p)
    (fun i => sumN 4%nat (fun j => K i j * Step04_j4 p j)).

Definition Step04_double_sum (K : Mat) (p : Param4) : R :=
  sumN 4%nat (fun i => sumN 4%nat (fun j => K i j * Step04_j4 p i * Step04_j4 p j)).

Definition Step04_explicit_quad (K : Mat) (p : Param4) : R :=
  K 0%nat 0%nat * Step04_j4 p 0%nat * Step04_j4 p 0%nat +
  K 0%nat 1%nat * Step04_j4 p 0%nat * Step04_j4 p 1%nat +
  K 0%nat 2%nat * Step04_j4 p 0%nat * Step04_j4 p 2%nat +
  K 0%nat 3%nat * Step04_j4 p 0%nat * Step04_j4 p 3%nat +
  K 1%nat 0%nat * Step04_j4 p 1%nat * Step04_j4 p 0%nat +
  K 1%nat 1%nat * Step04_j4 p 1%nat * Step04_j4 p 1%nat +
  K 1%nat 2%nat * Step04_j4 p 1%nat * Step04_j4 p 2%nat +
  K 1%nat 3%nat * Step04_j4 p 1%nat * Step04_j4 p 3%nat +
  K 2%nat 0%nat * Step04_j4 p 2%nat * Step04_j4 p 0%nat +
  K 2%nat 1%nat * Step04_j4 p 2%nat * Step04_j4 p 1%nat +
  K 2%nat 2%nat * Step04_j4 p 2%nat * Step04_j4 p 2%nat +
  K 2%nat 3%nat * Step04_j4 p 2%nat * Step04_j4 p 3%nat +
  K 3%nat 0%nat * Step04_j4 p 3%nat * Step04_j4 p 0%nat +
  K 3%nat 1%nat * Step04_j4 p 3%nat * Step04_j4 p 1%nat +
  K 3%nat 2%nat * Step04_j4 p 3%nat * Step04_j4 p 2%nat +
  K 3%nat 3%nat * Step04_j4 p 3%nat * Step04_j4 p 3%nat.

Definition Step04_explicit_sym_quad (K : Mat) (p : Param4) : R :=
  K 0%nat 0%nat * Step04_j4 p 0%nat * Step04_j4 p 0%nat +
  K 1%nat 1%nat * Step04_j4 p 1%nat * Step04_j4 p 1%nat +
  K 2%nat 2%nat * Step04_j4 p 2%nat * Step04_j4 p 2%nat +
  K 3%nat 3%nat * Step04_j4 p 3%nat * Step04_j4 p 3%nat +
  2%R * (K 0%nat 1%nat * Step04_j4 p 0%nat * Step04_j4 p 1%nat +
         K 0%nat 2%nat * Step04_j4 p 0%nat * Step04_j4 p 2%nat +
         K 0%nat 3%nat * Step04_j4 p 0%nat * Step04_j4 p 3%nat +
         K 1%nat 2%nat * Step04_j4 p 1%nat * Step04_j4 p 2%nat +
         K 1%nat 3%nat * Step04_j4 p 1%nat * Step04_j4 p 3%nat +
         K 2%nat 3%nat * Step04_j4 p 2%nat * Step04_j4 p 3%nat).

Lemma Step04_dot_bilinear_eq_double : forall K p,
  Step04_dot_bilinear K p = Step04_double_sum K p.
Proof.
  intros K p.
  unfold Step04_dot_bilinear, dot, Step04_double_sum.
  apply sumN_ext.
  intros i Hi.
  transitivity (sumN 4%nat (fun j => (K i j * Step04_j4 p j) * Step04_j4 p i)).
  - replace (Step04_j4 p i * sumN 4%nat (fun j => K i j * Step04_j4 p j))
      with (sumN 4%nat (fun j => K i j * Step04_j4 p j) * Step04_j4 p i) by ring.
    rewrite <- (sumN_scale_r 4%nat (Step04_j4 p i) (fun j => K i j * Step04_j4 p j)).
    reflexivity.
  - apply sumN_ext.
    intros j Hj.
    ring.
Qed.

Lemma Step04_double_sum_eq_explicit : forall K p,
  Step04_double_sum K p = Step04_explicit_quad K p.
Proof.
  intros K p.
  unfold Step04_double_sum, Step04_explicit_quad.
  repeat cbn [sumN].
  ring.
Qed.

Lemma Step04_explicit_quad_sym : forall K p,
  (forall i j, K i j = K j i) ->
  Step04_explicit_quad K p = Step04_explicit_sym_quad K p.
Proof.
  intros K p HK.
  unfold Step04_explicit_quad, Step04_explicit_sym_quad.
  rewrite (HK 1%nat 0%nat), (HK 2%nat 0%nat), (HK 2%nat 1%nat), (HK 3%nat 0%nat), (HK 3%nat 1%nat), (HK 3%nat 2%nat).
  ring.
Qed.

Theorem v0107_step04_gaussian_bilinear_expansion :
  forall (D Kdim : nat) (L_mat : Mat) (q : Vec) (K : Mat) (p : Param4),
    (forall i j, K i j = K j i) ->
    (- (1 / 2) * sumN Kdim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D Kdim L_mat) q)
    /\ (dot 4%nat (Step04_j4 p)
          (fun i => sumN 4%nat (fun j => K i j * Step04_j4 p j))
        = Step04_double_sum K p)
    /\ (- (1 / 2) * Step04_double_sum K p
        = - (1 / 2) * Step04_explicit_sym_quad K p).
Proof.
  intros D Kdim L_mat q K p HK.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D Kdim L_mat q).
  - apply Step04_dot_bilinear_eq_double.
  - rewrite (Step04_double_sum_eq_explicit K p).
    rewrite (Step04_explicit_quad_sym K p HK).
    reflexivity.
Qed.
