From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0011_step05_grouped_order_parameters :
  forall (Kdd Kdt Ktt uwD uwT upD upT umD umT
          qww qwp qwm qpp qpm qmm hD hT gw gp gm
          kc ka km Gw Gp Gm : R),
    ( (- (1/2)) *
        ( hD * (Kdd * hD + Kdt * hT + (kc * uwD) * gw + (ka * upD) * gp + (km * umD) * gm)
        + hT * (Kdt * hD + Ktt * hT + (kc * uwT) * gw + (ka * upT) * gp + (km * umT) * gm)
        + gw * ((kc * uwD) * hD + (kc * uwT) * hT + (kc * kc * qww) * gw + (kc * ka * qwp) * gp + (kc * km * qwm) * gm)
        + gp * ((ka * upD) * hD + (ka * upT) * hT + (kc * ka * qwp) * gw + (ka * ka * qpp) * gp + (ka * km * qpm) * gm)
        + gm * ((km * umD) * hD + (km * umT) * hT + (kc * km * qwm) * gw + (ka * km * qpm) * gp + (km * km * qmm) * gm) )
      =
      (- (1/2)) *
        ( Kdd * hD * hD + 2 * Kdt * hD * hT + Ktt * hT * hT
        + 2 * (kc * uwD) * gw * hD + 2 * (kc * uwT) * gw * hT
        + 2 * (ka * upD) * gp * hD + 2 * (ka * upT) * gp * hT
        + 2 * (km * umD) * gm * hD + 2 * (km * umT) * gm * hT
        + (kc * kc * qww) * gw * gw + 2 * (kc * ka * qwp) * gw * gp + 2 * (kc * km * qwm) * gw * gm
        + (ka * ka * qpp) * gp * gp + 2 * (ka * km * qpm) * gp * gm
        + (km * km * qmm) * gm * gm ) )
    /\
    ( qww * (kc * Gw) * (kc * Gw)
      + 2 * qwp * (kc * Gw) * (ka * Gp)
      + 2 * qwm * (kc * Gw) * (km * Gm)
      + qpp * (ka * Gp) * (ka * Gp)
      + 2 * qpm * (ka * Gp) * (km * Gm)
      + qmm * (km * Gm) * (km * Gm)
      =
      qww * (kc * kc) * Gw * Gw
      + 2 * qwp * (kc * ka) * Gw * Gp
      + 2 * qwm * (kc * km) * Gw * Gm
      + qpp * (ka * ka) * Gp * Gp
      + 2 * qpm * (ka * km) * Gp * Gm
      + qmm * (km * km) * Gm * Gm ).
Proof.
  intros.
  split.
  - apply (Rmult_eq_compat_l (- (1/2))).
    ring.
  - ring.
Qed.
