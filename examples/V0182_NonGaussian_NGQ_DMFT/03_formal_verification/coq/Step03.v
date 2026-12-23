From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step03_Fw (k0 : R) (rho Delt : nat -> R) (b : nat) : R :=
  k0 * rho b * Delt b.

Definition step03_Fpi
  (Fcur rho Delt Ract : nat -> R) (sig_pi : R) (b : nat) : R :=
  Fcur b * rho b * Delt b * Ract b / (sig_pi ^ 2).

Definition step03_w_diff (X Xnext : Param3) : Vec :=
  fun i => p_w Xnext i - p_w X i.

Definition step03_pi_diff (X Xnext : Param3) : Vec :=
  fun i => p_pi Xnext i - p_pi X i.

Definition step03_theta_diff (X : Param3) : Vec :=
  fun i => p_pi X i - p_mu X i.

Definition step03_mu_diff (eta_mu : R) (X Xnext : Param3) : Vec :=
  fun i =>
    p_mu Xnext i - p_mu X i - eta_mu * (p_pi X i - p_mu X i).

Definition step03_batch_total
  (N M : nat) (Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0 : R)
  (X Xnext Xhat : Param3)
  (phi phip psi : nat -> Vec)
  (rho Fcur Ftr Fnext inext tau Delt rval Ract Fhat tauhat Deltahat : nat -> R)
  (b : nat) : R :=
  Fhat b * (Fnext b - inext b - gamma * rho b * Ftr b)
  + tauhat b *
      (tau b - b_mu
       + dot M (step03_theta_diff X) (psi b) / sqrt (INR M))
  + Deltahat b *
      (Delt b - rval b
       + dot N (p_w X) (phi b) / sqrt (INR N)
       - gamma * dot N (p_w X) (phip b) / sqrt (INR N))
  + dot N (p_w Xhat) (step03_w_diff X Xnext)
  + dot N (p_pi Xhat) (step03_pi_diff X Xnext)
  + dot N (p_mu Xhat) (step03_mu_diff eta_mu X Xnext)
  - (eta_w / Bbatch) * step03_Fw k0 rho Delt b
      * dot N (p_w Xhat) (phi b) / sqrt (INR N)
  - (eta_pi / Bbatch) * step03_Fpi Fcur rho Delt Ract sig_pi b
      * dot M (p_pi Xhat) (psi b) / sqrt (INR M).

Definition step03_batch_kin
  (N M : nat) (Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0 : R)
  (X Xnext Xhat : Param3)
  (phi phip psi : nat -> Vec)
  (rho Fcur Ftr Fnext inext tau Delt rval Ract Fhat tauhat Deltahat : nat -> R)
  (b : nat) : R :=
  Fhat b * (Fnext b - inext b - gamma * rho b * Ftr b)
  + tauhat b * (tau b - b_mu)
  + Deltahat b * (Delt b - rval b)
  + dot N (p_w Xhat) (step03_w_diff X Xnext)
  + dot N (p_pi Xhat) (step03_pi_diff X Xnext)
  + dot N (p_mu Xhat) (step03_mu_diff eta_mu X Xnext).

Definition step03_batch_feat
  (N M : nat) (Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0 : R)
  (X Xnext Xhat : Param3)
  (phi phip psi : nat -> Vec)
  (rho Fcur Ftr Fnext inext tau Delt rval Ract Fhat tauhat Deltahat : nat -> R)
  (b : nat) : R :=
  Deltahat b * dot N (p_w X) (phi b) / sqrt (INR N)
  - gamma * Deltahat b * dot N (p_w X) (phip b) / sqrt (INR N)
  + tauhat b * dot M (step03_theta_diff X) (psi b) / sqrt (INR M)
  - (eta_w / Bbatch) * step03_Fw k0 rho Delt b
      * dot N (p_w Xhat) (phi b) / sqrt (INR N)
  - (eta_pi / Bbatch) * step03_Fpi Fcur rho Delt Ract sig_pi b
      * dot M (p_pi Xhat) (psi b) / sqrt (INR M).

Definition step03_S_total
  (N M B : nat) (Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0 : R)
  (X Xnext Xhat : Param3)
  (phi phip psi : nat -> Vec)
  (rho Fcur Ftr Fnext inext tau Delt rval Ract Fhat tauhat Deltahat : nat -> R) : R :=
  sumN B
    (fun b =>
       step03_batch_total N M Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0
         X Xnext Xhat phi phip psi rho Fcur Ftr Fnext inext tau Delt rval Ract
         Fhat tauhat Deltahat b).

Definition step03_S_kin
  (N M B : nat) (Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0 : R)
  (X Xnext Xhat : Param3)
  (phi phip psi : nat -> Vec)
  (rho Fcur Ftr Fnext inext tau Delt rval Ract Fhat tauhat Deltahat : nat -> R) : R :=
  sumN B
    (fun b =>
       step03_batch_kin N M Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0
         X Xnext Xhat phi phip psi rho Fcur Ftr Fnext inext tau Delt rval Ract
         Fhat tauhat Deltahat b).

Definition step03_S_feat
  (N M B : nat) (Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0 : R)
  (X Xnext Xhat : Param3)
  (phi phip psi : nat -> Vec)
  (rho Fcur Ftr Fnext inext tau Delt rval Ract Fhat tauhat Deltahat : nat -> R) : R :=
  sumN B
    (fun b =>
       step03_batch_feat N M Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0
         X Xnext Xhat phi phip psi rho Fcur Ftr Fnext inext tau Delt rval Ract
         Fhat tauhat Deltahat b).

Theorem v0182_ngq_step03_fourier_trace_split :
  forall (N M B : nat)
         (Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0 : R)
         (X Xnext Xhat : Param3)
         (phi phip psi : nat -> Vec)
         (rho Fcur Ftr Fnext inext tau Delt rval Ract Fhat tauhat Deltahat : nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    step03_S_total N M B Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0
      X Xnext Xhat phi phip psi rho Fcur Ftr Fnext inext tau Delt rval Ract
      Fhat tauhat Deltahat =
    step03_S_kin N M B Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0
      X Xnext Xhat phi phip psi rho Fcur Ftr Fnext inext tau Delt rval Ract
      Fhat tauhat Deltahat +
    step03_S_feat N M B Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0
      X Xnext Xhat phi phip psi rho Fcur Ftr Fnext inext tau Delt rval Ract
      Fhat tauhat Deltahat.
Proof.
  intros N M B Bbatch gamma eta_w eta_pi eta_mu sig_pi b_mu k0
         X Xnext Xhat phi phip psi rho Fcur Ftr Fnext inext tau Delt rval Ract
         Fhat tauhat Deltahat HN HM HB Hsig.
  unfold step03_S_total, step03_S_kin, step03_S_feat.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros b Hb.
  unfold step03_batch_total, step03_batch_kin, step03_batch_feat,
         step03_Fw, step03_Fpi, step03_w_diff, step03_pi_diff,
         step03_mu_diff, step03_theta_diff.
  field; repeat split;
    try lra;
    try nra;
    try (apply Rgt_not_eq; lra);
    try (symmetry; apply Rgt_not_eq; lra);
    try (apply Rgt_not_eq; nra);
    try (symmetry; apply Rgt_not_eq; nra);
    try (apply Rgt_not_eq; repeat apply Rmult_lt_0_compat;
         try lra; try nra; try (apply sqrt_lt_R0; lra));
    try (apply Rgt_not_eq, sqrt_lt_R0; lra);
    try (symmetry; apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
