From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step03_diff_pi_mu (X : Param4) : Vec :=
  fun j : nat => p4_pi X j - p4_mu X j.

Definition step03_J_phi (invN Deltahat : R) (X : Param4) : Vec :=
  fun j : nat => (invN * Deltahat) * p4_w X j.

Definition step03_J_phi_prime (invN gamma Deltahat : R) (X : Param4) : Vec :=
  fun j : nat => (-(invN * gamma * Deltahat)) * p4_w X j.

Definition step03_J_psi (invM tauhat : R) (X : Param4) : Vec :=
  fun j : nat => (invM * tauhat) * step03_diff_pi_mu X j.

Definition step03_G_eta (M : nat) (invM : R) (X : Param4) (psi : Vec) : R :=
  invM * dot M (p4_aux X) psi.

Definition step03_S_feat (N M : nat)
    (invN invM gamma Deltahat tauhat : R)
    (X : Param4) (phi phi_prime psi : Vec) : R :=
  dot N (step03_J_phi invN Deltahat X) phi
  + dot N (step03_J_phi_prime invN gamma Deltahat X) phi_prime
  + dot M (step03_J_psi invM tauhat X) psi.

Definition step03_S_kin
    (gamma rho Fhat Fcur Fnext inex Delt r Deltahat tauval cmu tauhat Xhateta etaNext etaCur Geta : R) : R :=
  Fhat * (Fnext - inex - gamma * rho * Fcur)
  + Deltahat * (Delt - r)
  + tauhat * (tauval - cmu)
  + Xhateta * (etaNext - etaCur - Geta).

Definition step03_S_total (N M : nat)
    (invN invM gamma rho Fhat Fcur Fnext inex Delt r Deltahat tauval cmu tauhat Xhateta etaNext etaCur Geta : R)
    (X : Param4) (phi phi_prime psi : Vec) : R :=
  Fhat * (Fnext - inex - gamma * rho * Fcur)
  + Deltahat * (Delt - r + invN * (dot N (p4_w X) phi - gamma * dot N (p4_w X) phi_prime))
  + tauhat * (tauval - cmu + invM * dot M (step03_diff_pi_mu X) psi)
  + Xhateta * (etaNext - etaCur - Geta).

Lemma step03_dot_J_phi : forall (N : nat) (invN Deltahat : R) (X : Param4) (phi : Vec),
  dot N (step03_J_phi invN Deltahat X) phi =
  (invN * Deltahat) * dot N (p4_w X) phi.
Proof.
  intros N invN Deltahat X phi.
  unfold dot, step03_J_phi.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma step03_dot_J_phi_prime : forall (N : nat) (invN gamma Deltahat : R) (X : Param4) (phi_prime : Vec),
  dot N (step03_J_phi_prime invN gamma Deltahat X) phi_prime =
  (-(invN * gamma * Deltahat)) * dot N (p4_w X) phi_prime.
Proof.
  intros N invN gamma Deltahat X phi_prime.
  unfold dot, step03_J_phi_prime.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Lemma step03_dot_J_psi : forall (M : nat) (invM tauhat : R) (X : Param4) (psi : Vec),
  dot M (step03_J_psi invM tauhat X) psi =
  (invM * tauhat) * dot M (step03_diff_pi_mu X) psi.
Proof.
  intros M invM tauhat X psi.
  unfold dot, step03_J_psi, step03_diff_pi_mu.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros j Hj.
  ring.
Qed.

Theorem v0193_ngq_step03_fourier_trace_split :
  forall (N M : nat)
         (invN invM gamma rho Fhat Fcur Fnext inex Delt r Deltahat tauval cmu tauhat Xhateta etaNext etaCur : R)
         (X : Param4) (phi phi_prime psi : Vec),
    step03_S_total N M invN invM gamma rho Fhat Fcur Fnext inex Delt r Deltahat tauval cmu tauhat
      Xhateta etaNext etaCur (step03_G_eta M invM X psi) X phi phi_prime psi =
    step03_S_kin gamma rho Fhat Fcur Fnext inex Delt r Deltahat tauval cmu tauhat
      Xhateta etaNext etaCur (step03_G_eta M invM X psi)
    + step03_S_feat N M invN invM gamma Deltahat tauhat X phi phi_prime psi.
Proof.
  intros N M invN invM gamma rho Fhat Fcur Fnext inex Delt r Deltahat tauval cmu tauhat
         Xhateta etaNext etaCur X phi phi_prime psi.
  unfold step03_S_total, step03_S_kin, step03_S_feat, step03_G_eta.
  rewrite step03_dot_J_phi.
  rewrite step03_dot_J_phi_prime.
  rewrite step03_dot_J_psi.
  ring.
Qed.
