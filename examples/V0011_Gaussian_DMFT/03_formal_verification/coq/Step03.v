From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0011_step03_multi_iteration_fourier_split :
  forall (L N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param3)
         (aux_path : nat -> AuxFieldsB)
         (s_of s_next_of : nat -> nat -> nat),
    sumN L (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
                      (phi n) (psi n) w_R
                      (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
                      (aux_path n) (s_of n) (s_next_of n)) =
    sumN L (fun n => S_kin_src_aux_step N M B b_mu
                      (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
                      (aux_path n)) +
    sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu
                      (phi n) (psi n) w_R
                      (X_path n) (Xhat_path n) (aux_path n)
                      (s_of n) (s_next_of n)).
Proof.
  intros L N M B gamma b_mu cw cpi cmu phi psi w_R
         X_path Xhat_path J_path aux_path s_of s_next_of.
  exact (eq07b_multi_iteration_fourier_split
           L N M B gamma b_mu cw cpi cmu phi psi w_R
           X_path Xhat_path J_path aux_path s_of s_next_of).
Qed.
