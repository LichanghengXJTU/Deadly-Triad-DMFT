From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0021_step05_grouped_order_parameters :
  forall
    HDD HDt Htt UwD Uwt UpD Upt UmD Umt UeD Uet
    Qww Qpp Qmm Qee Qwp Qwm Qwe Qpm Qpe Qme
    x1 x2 Jw Jp Jm Je
    kc ka kmu epsf Gw Gpi Gmu Geta
    QwwN QwpiN QpipiN QwmuN QpimuN QmumuN QwetaN QpietaN QmuetaN QetaetaN : R,
  ((-(1 / 2)) * (HDD * x1 ^ 2 + 2 * HDt * x1 * x2 + Htt * x2 ^ 2
    + 2 * (UwD * Jw * x1 + Uwt * Jw * x2 + UpD * Jp * x1
           + Upt * Jp * x2 + UmD * Jm * x1 + Umt * Jm * x2
           + UeD * Je * x1 + Uet * Je * x2)
    + Qww * Jw ^ 2 + Qpp * Jp ^ 2 + Qmm * Jm ^ 2 + Qee * Je ^ 2
    + 2 * Qwp * Jw * Jp + 2 * Qwm * Jw * Jm + 2 * Qwe * Jw * Je
    + 2 * Qpm * Jp * Jm + 2 * Qpe * Jp * Je + 2 * Qme * Jm * Je)
   =
   ((-(1 / 2)) * (HDD * x1 ^ 2 + 2 * HDt * x1 * x2 + Htt * x2 ^ 2)
    - (UwD * Jw * x1 + Uwt * Jw * x2 + UpD * Jp * x1
       + Upt * Jp * x2 + UmD * Jm * x1 + Umt * Jm * x2
       + UeD * Je * x1 + Uet * Je * x2)
    - (1 / 2) * (Qww * Jw ^ 2 + Qpp * Jp ^ 2 + Qmm * Jm ^ 2 + Qee * Je ^ 2
       + 2 * Qwp * Jw * Jp + 2 * Qwm * Jw * Jm + 2 * Qwe * Jw * Je
       + 2 * Qpm * Jp * Jm + 2 * Qpe * Jp * Je + 2 * Qme * Jm * Je)))
  /\
  (QwwN * (kc * Gw) ^ 2 + 2 * QwpiN * (kc * Gw) * (ka * Gpi)
   + QpipiN * (ka * Gpi) ^ 2
   + 2 * QwmuN * (kc * Gw) * (kmu * Gmu)
   + 2 * QpimuN * (ka * Gpi) * (kmu * Gmu)
   + QmumuN * (kmu * Gmu) ^ 2
   + 2 * QwetaN * (kc * Gw) * (epsf * Geta)
   + 2 * QpietaN * (ka * Gpi) * (epsf * Geta)
   + 2 * QmuetaN * (kmu * Gmu) * (epsf * Geta)
   + QetaetaN * (epsf * Geta) ^ 2
   =
   kc ^ 2 * QwwN * Gw ^ 2
   + 2 * kc * ka * QwpiN * Gw * Gpi
   + ka ^ 2 * QpipiN * Gpi ^ 2
   + 2 * kc * kmu * QwmuN * Gw * Gmu
   + 2 * ka * kmu * QpimuN * Gpi * Gmu
   + kmu ^ 2 * QmumuN * Gmu ^ 2
   + 2 * kc * epsf * QwetaN * Gw * Geta
   + 2 * ka * epsf * QpietaN * Gpi * Geta
   + 2 * kmu * epsf * QmuetaN * Gmu * Geta
   + epsf ^ 2 * QetaetaN * Geta ^ 2).
Proof.
  intros.
  split.
  - field; lra.
  - ring.
Qed.
