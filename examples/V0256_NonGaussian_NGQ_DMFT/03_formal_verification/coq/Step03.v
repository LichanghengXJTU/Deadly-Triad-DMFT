From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0256_ngq_step03_fourier_trace_split :
  forall (N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> Vec) (w_R : Vec)
         (X Xnext Xhat J : Param3) (aux : AuxFieldsB)
         (s_of s_next_of : nat -> nat),
    S_fourier_step_LHS N M B gamma b_mu cw cpi cmu phi psi w_R
      X Xnext Xhat J aux s_of s_next_of =
    S_kin_src_aux_step N M B b_mu X Xnext Xhat J aux +
    S_feature_linear_step N M B gamma cw cpi cmu phi psi w_R
      X Xhat aux s_of s_next_of.
Proof.
  intros N M B gamma b_mu cw cpi cmu phi psi w_R
         X Xnext Xhat J aux s_of s_next_of.
  assert (Hsum1 : forall f : nat -> R, sumN 1%nat f = f 0%nat + 0) by
    (intros f; simpl; ring).
  assert (H :=
    eq07b_multi_iteration_fourier_split
      1%nat N M B gamma b_mu cw cpi cmu
      (fun _ : nat => phi)
      (fun _ : nat => psi)
      w_R
      (fun k : nat => match k with 0%nat => X | S _ => Xnext end)
      (fun _ : nat => Xhat)
      (fun _ : nat => J)
      (fun _ : nat => aux)
      (fun _ : nat => s_of)
      (fun _ : nat => s_next_of)).
  repeat rewrite Hsum1 in H.
  lazy beta iota in H.
  lra.
Qed.
