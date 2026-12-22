From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step03_dot_scale_l : forall (n : nat) (c : R) (u v : Vec),
  dot n (fun j => c * u j) v = c * dot n u v.
Proof.
  intros n c u v.
  unfold dot.
  rewrite <- (sumN_scale_l n c (fun j => u j * v j)).
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma step03_dot_comb : forall (n : nat) (c1 c2 : R) (u1 u2 v : Vec),
  dot n (fun j => c1 * u1 j - c2 * u2 j) v
  = c1 * dot n u1 v - c2 * dot n u2 v.
Proof.
  intros n c1 c2 u1 u2 v.
  unfold dot.
  rewrite <- (sumN_scale_l n c1 (fun j => u1 j * v j)).
  rewrite <- (sumN_scale_l n c2 (fun j => u2 j * v j)).
  rewrite <- (sumN_minus n
    (fun j => c1 * (u1 j * v j))
    (fun j => c2 * (u2 j * v j))).
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Definition step03_kin_wtheta (N M : nat) (X Xnext Xhat : Param3) : R :=
  dot N (p_w Xhat) (fun j => p_w Xnext j - p_w X j)
  + dot M (p_pi Xhat) (fun j => p_pi Xnext j - p_pi X j)
  + dot M (p_mu Xhat) (fun j => p_mu Xnext j - p_mu X j).

Definition step03_kin_FDelta
  (gamma rho delta Ftr Fnext iNext rVal fhat deltahat : R) : R :=
  fhat * (Fnext - iNext - gamma * rho * Ftr) + deltahat * (delta - rVal).

Definition step03_kin_tau (tauhat tauVal mMu mPi : R) : R :=
  tauhat * (tauVal - mMu + mPi).

Definition step03_S_kin_ngq (N M : nat)
  (gamma rho delta fhat deltahat tauhat
   Ftr Fnext iNext rVal tauVal mMu mPi : R)
  (X Xnext Xhat : Param3) : R :=
  step03_kin_wtheta N M X Xnext Xhat
  + step03_kin_FDelta gamma rho delta Ftr Fnext iNext rVal fhat deltahat
  + step03_kin_tau tauhat tauVal mMu mPi.

Definition step03_J_phi (N B : nat)
  (eta_w rho delta deltahat : R) (X Xhat : Param3) : Vec :=
  fun j : nat =>
    (deltahat / sqrt (INR N)) * p_w X j
    - (((eta_w * rho * delta) / INR B) / sqrt (INR N)) * p_w Xhat j.

Definition step03_J_phip (N : nat) (gamma deltahat : R) (X : Param3) : Vec :=
  fun j : nat =>
    (- (gamma * deltahat / sqrt (INR N))) * p_w X j.

Definition step03_J_psi (M B : nat)
  (eta_pi Ftr rho delta Ract sigpi : R) (Xhat : Param3) : Vec :=
  fun j : nat =>
    (- ((((eta_pi * Ftr * rho * delta * Ract) / INR B)
             / sqrt (INR M)) / (sigpi ^ 2)))
      * p_pi Xhat j.

Definition step03_S_feat_ngq (N M B : nat)
  (gamma eta_w eta_pi rho delta Ftr Ract sigpi deltahat : R)
  (X Xhat : Param3) (phi_s phi_next psi_s : Vec) : R :=
  dot N (step03_J_phi N B eta_w rho delta deltahat X Xhat) phi_s
  + dot N (step03_J_phip N gamma deltahat X) phi_next
  + dot M (step03_J_psi M B eta_pi Ftr rho delta Ract sigpi Xhat) psi_s.

Definition step03_S_tot (N M B : nat)
  (gamma eta_w eta_pi rho delta fhat deltahat tauhat
   Ftr Fnext iNext rVal tauVal mMu mPi Ract sigpi : R)
  (X Xnext Xhat : Param3) (phi_s phi_next psi_s : Vec) : R :=
  dot N (p_w Xhat) (fun j => p_w Xnext j - p_w X j)
  + dot M (p_pi Xhat) (fun j => p_pi Xnext j - p_pi X j)
  + dot M (p_mu Xhat) (fun j => p_mu Xnext j - p_mu X j)
  + fhat * (Fnext - iNext - gamma * rho * Ftr)
  + deltahat * (delta - rVal
                 - (gamma / sqrt (INR N)) * dot N (p_w X) phi_next
                 + (1 / sqrt (INR N)) * dot N (p_w X) phi_s)
  + tauhat * (tauVal - mMu + mPi)
  - (((eta_w * rho * delta) / INR B) / sqrt (INR N))
      * dot N (p_w Xhat) phi_s
  - ((((eta_pi * Ftr * rho * delta * Ract) / INR B)
          / sqrt (INR M)) / (sigpi ^ 2))
      * dot M (p_pi Xhat) psi_s.

Theorem v0111_ngq_step03_fourier_trace_split :
  forall (N M B : nat)
    (gamma eta_w eta_pi rho delta fhat deltahat tauhat
     Ftr Fnext iNext rVal tauVal mMu mPi Ract sigpi : R)
    (X Xnext Xhat : Param3) (phi_s phi_next psi_s : Vec),
    INR B <> 0 ->
    sqrt (INR N) <> 0 ->
    sqrt (INR M) <> 0 ->
    sigpi <> 0 ->
    step03_S_tot N M B gamma eta_w eta_pi rho delta fhat deltahat tauhat
      Ftr Fnext iNext rVal tauVal mMu mPi Ract sigpi X Xnext Xhat
      phi_s phi_next psi_s =
    step03_S_kin_ngq N M gamma rho delta fhat deltahat tauhat
      Ftr Fnext iNext rVal tauVal mMu mPi X Xnext Xhat
    + step03_S_feat_ngq N M B gamma eta_w eta_pi rho delta Ftr Ract sigpi deltahat
      X Xhat phi_s phi_next psi_s.
Proof.
  intros N M B gamma eta_w eta_pi rho delta fhat deltahat tauhat
    Ftr Fnext iNext rVal tauVal mMu mPi Ract sigpi
    X Xnext Xhat phi_s phi_next psi_s
    H_B H_sN H_sM H_sig.
  assert (H_sig2 : sigpi ^ 2 <> 0)
    by (intro Hsq; apply H_sig; nra).
  unfold step03_S_tot, step03_S_kin_ngq, step03_S_feat_ngq,
         step03_kin_wtheta, step03_kin_FDelta, step03_kin_tau,
         step03_J_phi, step03_J_phip, step03_J_psi.
  rewrite step03_dot_comb.
  repeat rewrite step03_dot_scale_l.
  field; repeat split; try assumption; try lra; try nra.
Qed.
