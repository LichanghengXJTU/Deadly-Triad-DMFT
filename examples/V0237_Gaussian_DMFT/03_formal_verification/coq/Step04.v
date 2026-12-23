From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step04_K_entry (K11 K12 K22 K33 K34 K44 : R) (a b : nat) : R :=
  match a, b with
  | 0%nat, 0%nat => K11
  | 0%nat, 1%nat => K12
  | 1%nat, 0%nat => K12
  | 1%nat, 1%nat => K22
  | 2%nat, 2%nat => K33
  | 2%nat, 3%nat => K34
  | 3%nat, 2%nat => K34
  | 3%nat, 3%nat => K44
  | _, _ => 0
  end.

Definition step04_sec (p : Param4) (a : nat) : Vec :=
  match a with
  | 0%nat => p4_w p
  | 1%nat => p4_pi p
  | 2%nat => p4_mu p
  | 3%nat => p4_aux p
  | _ => fun _ : nat => 0
  end.

Theorem v0237_step04_gaussian_bilinear_expansion :
  forall (N M D K_dim : nat) (L_mat : Mat) (q : Vec)
         (p : Param4) (Jsec : nat -> Vec)
         (K11 K12 K22 K33 K34 K44 : R),
    ( - (1 / 2) * sumN K_dim
          (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( sumN 4 (fun a => sumN 4 (fun b =>
          step04_K_entry K11 K12 K22 K33 K34 K44 a b *
          dot N (step04_sec p a) (Jsec a) *
          dot N (step04_sec p b) (Jsec b)))
      =
      K11 * (dot N (p4_w p) (Jsec 0%nat)) ^ 2
      + 2 * K12 * (dot N (p4_w p) (Jsec 0%nat))
              * (dot N (p4_pi p) (Jsec 1%nat))
      + K22 * (dot N (p4_pi p) (Jsec 1%nat)) ^ 2
      + K33 * (dot N (p4_mu p) (Jsec 2%nat)) ^ 2
      + 2 * K34 * (dot N (p4_mu p) (Jsec 2%nat))
              * (dot N (p4_aux p) (Jsec 3%nat))
      + K44 * (dot N (p4_aux p) (Jsec 3%nat)) ^ 2 ).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - apply eq08_gaussian_factor_quadratic_identity.
  - unfold sumN, step04_K_entry, step04_sec.
    simpl.
    ring.
Qed.
