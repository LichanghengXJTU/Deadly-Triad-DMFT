From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step04_param4_comp (p : Param4) (a : nat) (i : nat) : R :=
  match a with
  | 0%nat => p4_w p i
  | 1%nat => p4_pi p i
  | 2%nat => p4_mu p i
  | _ => p4_aux p i
  end.

Definition Step04_quad4_at (p : Param4) (K : nat -> nat -> R) (i : nat) : R :=
      Step04_param4_comp p 0%nat i * K 0%nat 0%nat * Step04_param4_comp p 0%nat i
    + Step04_param4_comp p 0%nat i * K 0%nat 1%nat * Step04_param4_comp p 1%nat i
    + Step04_param4_comp p 0%nat i * K 0%nat 2%nat * Step04_param4_comp p 2%nat i
    + Step04_param4_comp p 0%nat i * K 0%nat 3%nat * Step04_param4_comp p 3%nat i
    + Step04_param4_comp p 1%nat i * K 1%nat 0%nat * Step04_param4_comp p 0%nat i
    + Step04_param4_comp p 1%nat i * K 1%nat 1%nat * Step04_param4_comp p 1%nat i
    + Step04_param4_comp p 1%nat i * K 1%nat 2%nat * Step04_param4_comp p 2%nat i
    + Step04_param4_comp p 1%nat i * K 1%nat 3%nat * Step04_param4_comp p 3%nat i
    + Step04_param4_comp p 2%nat i * K 2%nat 0%nat * Step04_param4_comp p 0%nat i
    + Step04_param4_comp p 2%nat i * K 2%nat 1%nat * Step04_param4_comp p 1%nat i
    + Step04_param4_comp p 2%nat i * K 2%nat 2%nat * Step04_param4_comp p 2%nat i
    + Step04_param4_comp p 2%nat i * K 2%nat 3%nat * Step04_param4_comp p 3%nat i
    + Step04_param4_comp p 3%nat i * K 3%nat 0%nat * Step04_param4_comp p 0%nat i
    + Step04_param4_comp p 3%nat i * K 3%nat 1%nat * Step04_param4_comp p 1%nat i
    + Step04_param4_comp p 3%nat i * K 3%nat 2%nat * Step04_param4_comp p 2%nat i
    + Step04_param4_comp p 3%nat i * K 3%nat 3%nat * Step04_param4_comp p 3%nat i.

Definition Step04_bilinear_quad (N : nat) (p : Param4) (K : nat -> nat -> R) : R :=
  sumN N (fun i => Step04_quad4_at p K i).

Definition Step04_bilinear_explicit (N : nat) (p : Param4) (K : nat -> nat -> R) : R :=
  sumN N (fun i =>
    K 0%nat 0%nat * (Step04_param4_comp p 0%nat i) ^ 2%nat
  + K 1%nat 1%nat * (Step04_param4_comp p 1%nat i) ^ 2%nat
  + K 2%nat 2%nat * (Step04_param4_comp p 2%nat i) ^ 2%nat
  + K 3%nat 3%nat * (Step04_param4_comp p 3%nat i) ^ 2%nat
  + 2 * K 0%nat 1%nat * Step04_param4_comp p 0%nat i * Step04_param4_comp p 1%nat i
  + 2 * K 0%nat 2%nat * Step04_param4_comp p 0%nat i * Step04_param4_comp p 2%nat i
  + 2 * K 0%nat 3%nat * Step04_param4_comp p 0%nat i * Step04_param4_comp p 3%nat i
  + 2 * K 1%nat 2%nat * Step04_param4_comp p 1%nat i * Step04_param4_comp p 2%nat i
  + 2 * K 1%nat 3%nat * Step04_param4_comp p 1%nat i * Step04_param4_comp p 3%nat i
  + 2 * K 2%nat 3%nat * Step04_param4_comp p 2%nat i * Step04_param4_comp p 3%nat i).

Definition Step04_S_GA (N : nat) (p : Param4) (K : nat -> nat -> R) : R :=
  - (1 / 2) * Step04_bilinear_quad N p K.

Theorem v0037_step04_gaussian_bilinear_expansion :
  forall (N D K_dim : nat) (L_mat : nat -> nat -> R) (q : Vec)
         (p : Param4) (K : nat -> nat -> R),
    (forall a b : nat, K a b = K b a) ->
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2%nat)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (Step04_S_GA N p K = - (1 / 2) * Step04_bilinear_explicit N p K).
Proof.
  intros N D K_dim L_mat q p K HK.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq08_gaussian_factor_quadratic_identity D K_dim L_mat q).
  - unfold Step04_S_GA.
    assert (Hquad :
      Step04_bilinear_quad N p K = Step04_bilinear_explicit N p K).
    { unfold Step04_bilinear_quad, Step04_bilinear_explicit, Step04_quad4_at.
      apply sumN_ext.
      intros i Hi.
      assert (H10 : K 1%nat 0%nat = K 0%nat 1%nat) by apply HK.
      assert (H20 : K 2%nat 0%nat = K 0%nat 2%nat) by apply HK.
      assert (H21 : K 2%nat 1%nat = K 1%nat 2%nat) by apply HK.
      assert (H30 : K 3%nat 0%nat = K 0%nat 3%nat) by apply HK.
      assert (H31 : K 3%nat 1%nat = K 1%nat 3%nat) by apply HK.
      assert (H32 : K 3%nat 2%nat = K 2%nat 3%nat) by apply HK.
      rewrite H10, H20, H21, H30, H31, H32.
      ring.
    }
    rewrite Hquad.
    reflexivity.
Qed.
