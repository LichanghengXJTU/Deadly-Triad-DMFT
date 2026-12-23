From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_K4
    (K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 : R)
    (a b : nat) : R :=
  match a, b with
  | 0%nat, 0%nat => K11
  | 1%nat, 1%nat => K22
  | 2%nat, 2%nat => K33
  | 3%nat, 3%nat => K44
  | 0%nat, 1%nat => K12
  | 1%nat, 0%nat => K12
  | 0%nat, 2%nat => K13
  | 2%nat, 0%nat => K13
  | 0%nat, 3%nat => K14
  | 3%nat, 0%nat => K14
  | 1%nat, 2%nat => K23
  | 2%nat, 1%nat => K23
  | 1%nat, 3%nat => K24
  | 3%nat, 1%nat => K24
  | 2%nat, 3%nat => K34
  | 3%nat, 2%nat => K34
  | _, _ => 0
  end.

Definition step04_curr4 (p : Param4) (a : nat) : Vec :=
  match a with
  | 0%nat => p4_w p
  | 1%nat => p4_pi p
  | 2%nat => p4_mu p
  | _ => p4_aux p
  end.

Lemma step04_dot_comm :
  forall (N : nat) (u v : Vec), dot N u v = dot N v u.
Proof.
  intros N u v.
  unfold dot.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma step04_bilinear_four_sector_expansion :
  forall (N : nat) (p : Param4)
         (K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 : R),
    sumN 4 (fun a =>
      sumN 4 (fun b =>
        step04_K4 K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 a b *
        dot N (step04_curr4 p a) (step04_curr4 p b)))
    =
    K11 * dot N (p4_w p) (p4_w p)
    + K22 * dot N (p4_pi p) (p4_pi p)
    + K33 * dot N (p4_mu p) (p4_mu p)
    + K44 * dot N (p4_aux p) (p4_aux p)
    + 2 * K12 * dot N (p4_w p) (p4_pi p)
    + 2 * K13 * dot N (p4_w p) (p4_mu p)
    + 2 * K14 * dot N (p4_w p) (p4_aux p)
    + 2 * K23 * dot N (p4_pi p) (p4_mu p)
    + 2 * K24 * dot N (p4_pi p) (p4_aux p)
    + 2 * K34 * dot N (p4_mu p) (p4_aux p).
Proof.
  intros N p K11 K12 K13 K14 K22 K23 K24 K33 K34 K44.
  cbn [sumN step04_K4 step04_curr4].
  rewrite (step04_dot_comm N (p4_pi p) (p4_w p)).
  rewrite (step04_dot_comm N (p4_mu p) (p4_w p)).
  rewrite (step04_dot_comm N (p4_aux p) (p4_w p)).
  rewrite (step04_dot_comm N (p4_mu p) (p4_pi p)).
  rewrite (step04_dot_comm N (p4_aux p) (p4_pi p)).
  rewrite (step04_dot_comm N (p4_aux p) (p4_mu p)).
  ring.
Qed.

Theorem v0144_step04_gaussian_bilinear_expansion :
  forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N : nat) (p : Param4)
         (K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 : R),
    - (1 / 2) *
        sumN K_dim (fun k =>
          (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) *
        sumN 4 (fun a =>
          sumN 4 (fun b =>
            step04_K4 K11 K12 K13 K14 K22 K23 K24 K33 K34 K44 a b *
            dot N (step04_curr4 p a) (step04_curr4 p b)))
      =
    - (1 / 2) *
        (K11 * dot N (p4_w p) (p4_w p)
         + K22 * dot N (p4_pi p) (p4_pi p)
         + K33 * dot N (p4_mu p) (p4_mu p)
         + K44 * dot N (p4_aux p) (p4_aux p)
         + 2 * K12 * dot N (p4_w p) (p4_pi p)
         + 2 * K13 * dot N (p4_w p) (p4_mu p)
         + 2 * K14 * dot N (p4_w p) (p4_aux p)
         + 2 * K23 * dot N (p4_pi p) (p4_mu p)
         + 2 * K24 * dot N (p4_pi p) (p4_aux p)
         + 2 * K34 * dot N (p4_mu p) (p4_aux p)).
Proof.
  intros D K_dim L_mat q N p K11 K12 K13 K14 K22 K23 K24 K33 K34 K44.
  split.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - rewrite (step04_bilinear_four_sector_expansion
               N p K11 K12 K13 K14 K22 K23 K24 K33 K34 K44).
    reflexivity.
Qed.
