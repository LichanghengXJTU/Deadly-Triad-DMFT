From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0061_ngq_step03_fourier_trace_split :
  forall (N M D4 B : nat)
         (gamma b_mu b_aux4 cw cpi cmu c4 : R)
         (phi psi feat4 : nat -> Vec) (w_R : Vec)
         (Xn Xnext Xhat J : Param4) (aux : AuxFieldsB)
         (F4 fl fhat : nat -> R)
         (s sn s4 : nat -> nat),
    S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
      phi psi feat4 w_R Xn Xnext Xhat J aux F4 fl fhat s sn s4 =
    S_kin_4sec_step N M D4 B b_mu b_aux4 Xn Xnext Xhat J aux fl fhat +
    S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
      phi psi feat4 w_R Xn Xhat aux F4 fhat s sn s4.
Proof.
  intros N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
         phi psi feat4 w_R Xn Xnext Xhat J aux F4 fl fhat s sn s4.
  assert (Hsum1 : forall g : nat -> R, sumN 1%nat g = g 0%nat).
  { intro g. cbn [sumN]. ring. }
  pose proof
    (eq41_multi_iteration_fourier_4sec_split
       1%nat N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
       (fun _ : nat => phi) (fun _ : nat => psi) (fun _ : nat => feat4)
       w_R
       (fun n : nat => match n with O => Xn | S _ => Xnext end)
       (fun _ : nat => Xhat) (fun _ : nat => J) (fun _ : nat => aux)
       (fun _ : nat => F4) (fun _ : nat => fl) (fun _ : nat => fhat)
       (fun _ : nat => s) (fun _ : nat => sn) (fun _ : nat => s4)) as H.
  repeat rewrite Hsum1 in H.
  cbv beta iota in H.
  exact H.
Qed.
