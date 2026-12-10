From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0027_step05_grouped_order_parameters :
  forall (Dvar tvar Gw Gpi Gmu HDD HDt UwD UpiD UmuD Htt Uwt Upit UmuT
          Qww Qwp Qwm Qpp Qpm Qmm kc ka kmu qww qwp qwm qpp qpm qmm : R),
  -(1/2) * (
       Dvar * (HDD * Dvar + HDt * tvar + UwD * Gw + UpiD * Gpi + UmuD * Gmu)
     + tvar * (HDt * Dvar + Htt * tvar + Uwt * Gw + Upit * Gpi + UmuT * Gmu)
     + Gw * (UwD * Dvar + Uwt * tvar + Qww * Gw + Qwp * Gpi + Qwm * Gmu)
     + Gpi * (UpiD * Dvar + Upit * tvar + Qwp * Gw + Qpp * Gpi + Qpm * Gmu)
     + Gmu * (UmuD * Dvar + UmuT * tvar + Qwm * Gw + Qpm * Gpi + Qmm * Gmu))
  =
  -(1/2) * (
       Dvar^2 * HDD + 2 * Dvar * tvar * HDt + tvar^2 * Htt
     + 2 * Dvar * Gw * UwD + 2 * Dvar * Gpi * UpiD + 2 * Dvar * Gmu * UmuD
     + 2 * tvar * Gw * Uwt + 2 * tvar * Gpi * Upit + 2 * tvar * Gmu * UmuT
     + Gw^2 * Qww + 2 * Gw * Gpi * Qwp + 2 * Gw * Gmu * Qwm
     + Gpi^2 * Qpp + 2 * Gpi * Gmu * Qpm + Gmu^2 * Qmm)
  /\
  -(1/2) * (
       (kc * Gw) * (qww * (kc * Gw) + qwp * (ka * Gpi) + qwm * (kmu * Gmu))
     + (ka * Gpi) * (qwp * (kc * Gw) + qpp * (ka * Gpi) + qpm * (kmu * Gmu))
     + (kmu * Gmu) * (qwm * (kc * Gw) + qpm * (ka * Gpi) + qmm * (kmu * Gmu)))
  =
  -(1/2) * (
       kc^2 * qww * Gw^2
     + 2 * kc * ka * qwp * Gw * Gpi
     + 2 * kc * kmu * qwm * Gw * Gmu
     + ka^2 * qpp * Gpi^2
     + 2 * ka * kmu * qpm * Gpi * Gmu
     + kmu^2 * qmm * Gmu^2).
Proof.
  intros.
  split.
  - field; lra.
  - field; lra.
Qed.
