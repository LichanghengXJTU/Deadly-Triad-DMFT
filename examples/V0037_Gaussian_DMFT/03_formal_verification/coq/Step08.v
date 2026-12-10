From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0037_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau yD ytau : R)
         (Xhat_w Xhat_pi Xhat_mu Xhat_eta
          Xnext_w Xnext_pi Xnext_mu Xnext_eta
          X_w X_pi X_mu X_eta
          Drift_w Drift_pi Drift_mu Drift_eta
          zeta_w zeta_pi zeta_mu zeta_eta : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (Hdd * (Hdd * uD ^ 2 + 2 * Hdt * uD * utau + Htt * utau ^ 2)
       = (Hdd * uD + Hdt * utau) ^ 2
         + (Hdd * Htt - Hdt ^ 2) * utau ^ 2)
    /\
    ((Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
       / (Hdd * Htt - Hdt ^ 2)
       = (Htt / (Hdd * Htt - Hdt ^ 2)) * uD ^ 2
         + ((-(2 * Hdt)) / (Hdd * Htt - Hdt ^ 2)) * uD * utau
         + (Hdd / (Hdd * Htt - Hdt ^ 2)) * utau ^ 2)
    /\
    (Htt * (Hdd * uD + Hdt * utau - yD) ^ 2
       - 2 * Hdt * (Hdd * uD + Hdt * utau - yD)
               * (Hdt * uD + Htt * utau - ytau)
       + Hdd * (Hdt * uD + Htt * utau - ytau) ^ 2
       =
       (Hdd * Htt - Hdt ^ 2)
         * (Hdd * uD ^ 2 + 2 * Hdt * uD * utau + Htt * utau ^ 2
            - 2 * (yD * uD + ytau * utau))
       + (Htt * yD ^ 2 - 2 * Hdt * yD * ytau + Hdd * ytau ^ 2))
    /\
    (Xhat_w * (Xnext_w - X_w)
       + Xhat_pi * (Xnext_pi - X_pi)
       + Xhat_mu * (Xnext_mu - X_mu)
       + Xhat_eta * (Xnext_eta - X_eta)
       - (Xhat_w * Drift_w + Xhat_pi * Drift_pi
          + Xhat_mu * Drift_mu + Xhat_eta * Drift_eta)
       - (Xhat_w * zeta_w + Xhat_pi * zeta_pi
          + Xhat_mu * zeta_mu + Xhat_eta * zeta_eta)
       =
       Xhat_w * (Xnext_w - (X_w + Drift_w + zeta_w))
       + Xhat_pi * (Xnext_pi - (X_pi + Drift_pi + zeta_pi))
       + Xhat_mu * (Xnext_mu - (X_mu + Drift_mu + zeta_mu))
       + Xhat_eta * (Xnext_eta - (X_eta + Drift_eta + zeta_eta))).
Proof.
  intros Hdd Hdt Htt uD utau yD ytau
         Xhat_w Xhat_pi Xhat_mu Xhat_eta
         Xnext_w Xnext_pi Xnext_mu Xnext_eta
         X_w X_pi X_mu X_eta
         Drift_w Drift_pi Drift_mu Drift_eta
         zeta_w zeta_pi zeta_mu zeta_eta Hdet.
  repeat split.
  - ring.
  - field; repeat split; try assumption;
    try (replace (Hdt * Hdt) with (Hdt ^ 2) by ring; assumption);
    try lra; try nra.
  - ring.
  - ring.
Qed.
