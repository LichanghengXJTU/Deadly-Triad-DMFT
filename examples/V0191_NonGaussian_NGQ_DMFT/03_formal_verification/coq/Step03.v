From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0191_ngq_step03_fourier_trace_split :
  forall (N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> nat -> Vec) (w_R : Vec)
         (X0 X1 Xhat Jp : Param3) (aux : AuxFieldsB)
         (s0 s1 : nat -> nat),
    sumN (1%nat) (fun _ : nat =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi 0%nat) (psi 0%nat) w_R X0 X1 Xhat Jp aux s0 s1) =
    sumN (1%nat) (fun _ : nat =>
      S_kin_src_aux_step N M B b_mu X0 X1 Xhat Jp aux) +
    sumN (1%nat) (fun _ : nat =>
      S_feature_linear_step N M B gamma cw cpi cmu
        (phi 0%nat) (psi 0%nat) w_R X0 Xhat aux s0 s1).
Proof.
  intros N M B gamma b_mu cw cpi cmu phi psi w_R X0 X1 Xhat Jp aux s0 s1.
  exact (eq07b_multi_iteration_fourier_split
           (1%nat) N M B gamma b_mu cw cpi cmu phi psi w_R
           (fun n : nat => match n with
                           | O => X0
                           | S _ => X1
                           end)
           (fun _ : nat => Xhat)
           (fun _ : nat => Jp)
           (fun _ : nat => aux)
           (fun _ : nat => s0)
           (fun _ : nat => s1)).
Qed.
