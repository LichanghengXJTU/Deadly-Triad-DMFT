From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0023_step05_grouped_order_parameters :
  forall (Hdd Hdt Htt UwD UwT UpD UpT UmD UmT
          Qww Qpp Qmm Qwp Qwm Qpm
          Xd Xt Xhw Xhp Xhm kc ka km Gw Gp Gm : R),
    and
      ((Hdd * Xd * Xd + Hdt * Xd * Xt + Hdt * Xt * Xd + Htt * Xt * Xt
        + UwD * Xd * Xhw + UwD * Xhw * Xd + UwT * Xt * Xhw + UwT * Xhw * Xt
        + UpD * Xd * Xhp + UpD * Xhp * Xd + UpT * Xt * Xhp + UpT * Xhp * Xt
        + UmD * Xd * Xhm + UmD * Xhm * Xd + UmT * Xt * Xhm + UmT * Xhm * Xt
        + Qww * Xhw * Xhw + Qpp * Xhp * Xhp + Qmm * Xhm * Xhm
        + Qwp * Xhw * Xhp + Qwp * Xhp * Xhw
        + Qwm * Xhw * Xhm + Qwm * Xhm * Xhw
        + Qpm * Xhp * Xhm + Qpm * Xhm * Xhp)
       =
       (Hdd * Xd ^ 2 + 2 * Hdt * Xd * Xt + Htt * Xt ^ 2
        + 2 * UwD * Xd * Xhw + 2 * UwT * Xt * Xhw
        + 2 * UpD * Xd * Xhp + 2 * UpT * Xt * Xhp
        + 2 * UmD * Xd * Xhm + 2 * UmT * Xt * Xhm
        + Qww * Xhw ^ 2 + Qpp * Xhp ^ 2 + Qmm * Xhm ^ 2
        + 2 * Qwp * Xhw * Xhp + 2 * Qwm * Xhw * Xhm + 2 * Qpm * Xhp * Xhm))
      ((Qww * (kc * Gw) ^ 2 + Qpp * (ka * Gp) ^ 2 + Qmm * (km * Gm) ^ 2
        + 2 * Qwp * (kc * Gw) * (ka * Gp)
        + 2 * Qwm * (kc * Gw) * (km * Gm)
        + 2 * Qpm * (ka * Gp) * (km * Gm)
       =
       Qww * kc ^ 2 * Gw ^ 2 + Qpp * ka ^ 2 * Gp ^ 2 + Qmm * km ^ 2 * Gm ^ 2
        + 2 * Qwp * kc * ka * Gw * Gp
        + 2 * Qwm * kc * km * Gw * Gm
        + 2 * Qpm * ka * km * Gp * Gm)).
Proof.
  intros.
  apply conj.
  - ring.
  - ring.
Qed.
