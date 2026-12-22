From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0086_ngq_step03_fourier_trace_split :
  forall (N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> Vec) (w_R : Vec)
         (X Xnext Xhat J : Param3) (aux : AuxFieldsB)
         (s s_next : nat -> nat),
    S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
      phi psi w_R X Xnext Xhat J aux s s_next =
    S_kin_src_aux_step N M B b_mu X Xnext Xhat J aux +
    S_feature_linear_step N M B gamma cw cpi cmu
      phi psi w_R X Xhat aux s s_next.
Proof.
  intros N M B gamma b_mu cw cpi cmu phi psi w_R X Xnext Xhat J aux s s_next.
  pose proof
    (eq07b_multi_iteration_fourier_split
       1 N M B gamma b_mu cw cpi cmu
       (fun (_ : nat) => phi)
       (fun (_ : nat) => psi)
       w_R
       (fun n : nat => match n with O => X | S _ => Xnext end)
       (fun (_ : nat) => Xhat)
       (fun (_ : nat) => J)
       (fun (_ : nat) => aux)
       (fun (_ : nat) => s)
       (fun (_ : nat) => s_next)) as H.
  cbn [sumN] in H.
  ring_simplify in H.
  exact H.
Qed.
