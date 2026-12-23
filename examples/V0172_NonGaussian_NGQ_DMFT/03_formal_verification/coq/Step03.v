From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0172_ngq_step03_fourier_trace_split :
  forall (N M D4 B : nat)
         (gamma b_mu b_aux4 cw cpi cmu c4 : R)
         (phi psi feat4 : nat -> Vec) (w_R : Vec)
         (X_cur X_next Xhat J : Param4) (aux : AuxFieldsB)
         (F4 fl4 fhat4 : nat -> R)
         (s_of s_next_of s4_of : nat -> nat),
    S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
      phi psi feat4 w_R X_cur X_next Xhat J aux F4 fl4 fhat4
      s_of s_next_of s4_of
    =
    S_kin_4sec_step N M D4 B b_mu b_aux4
      X_cur X_next Xhat J aux fl4 fhat4
    +
    S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
      phi psi feat4 w_R X_cur Xhat aux F4 fhat4
      s_of s_next_of s4_of.
Proof.
  intros N M D4 B gamma b_mu b_aux4 cw cpi cmu c4 phi psi feat4 w_R
         X_cur X_next Xhat J aux F4 fl4 fhat4 s_of s_next_of s4_of.
  pose proof (eq41_multi_iteration_fourier_4sec_split
       1%nat N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
       (fun _ : nat => phi)
       (fun _ : nat => psi)
       (fun _ : nat => feat4)
       w_R
       (fun n : nat => match n with
                       | O => X_cur
                       | S _ => X_next
                       end)
       (fun _ : nat => Xhat)
       (fun _ : nat => J)
       (fun _ : nat => aux)
       (fun _ : nat => F4)
       (fun _ : nat => fl4)
       (fun _ : nat => fhat4)
       (fun _ : nat => s_of)
       (fun _ : nat => s_next_of)
       (fun _ : nat => s4_of)) as Hsum.
  cbv beta iota zeta delta [sumN] in Hsum.
  repeat rewrite Rplus_0_l in Hsum.
  repeat rewrite Rplus_0_r in Hsum.
  exact Hsum.
Qed.
