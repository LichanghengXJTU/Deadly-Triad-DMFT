From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0057_ngq_step03_fourier_trace_split :
  forall (N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> Vec) (w_R : Vec)
         (X_cur X_next Xhat J : Param3) (aux : AuxFieldsB)
         (s_of s_next_of : nat -> nat),
    S_fourier_step_LHS N M B gamma b_mu cw cpi cmu phi psi w_R
      X_cur X_next Xhat J aux s_of s_next_of =
    S_kin_src_aux_step N M B b_mu X_cur X_next Xhat J aux +
    S_feature_linear_step N M B gamma cw cpi cmu phi psi w_R
      X_cur Xhat aux s_of s_next_of.
Proof.
  intros N M B gamma b_mu cw cpi cmu phi psi w_R
         X_cur X_next Xhat J aux s_of s_next_of.
  pose proof
    (eq07b_multi_iteration_fourier_split
       1%nat N M B gamma b_mu cw cpi cmu
       (fun (_ : nat) => phi)
       (fun (_ : nat) => psi)
       w_R
       (fun n : nat => match n with O => X_cur | S _ => X_next end)
       (fun (_ : nat) => Xhat)
       (fun (_ : nat) => J)
       (fun (_ : nat) => aux)
       (fun (_ : nat) => s_of)
       (fun (_ : nat) => s_next_of)) as H.
  cbn [sumN] in H.
  lra.
Qed.
