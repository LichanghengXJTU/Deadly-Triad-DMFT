From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0002_step05_grouped_order_parameters :
  forall (KDD KDt KtD Ktt Kpp Kwp Kpw : R)
         (L1 L2 L3 L4 F1 F3 kc ka kmu : R)
         (Gw Gpi Gmu qww qwp qpw qpp qwm qmw qpm qmp qmm a S_kin : R),
  a = - (1 / 2) ->
  S_kin + a * (KDD * (L1 + kc * F1)^2
             + KDt * (L1 + kc * F1) * L2
             + KtD * L2 * (L1 + kc * F1)
             + Ktt * L2^2
             + Kpp * (L3 + L4 + ka * F3)^2
             + Kwp * (L1 + kc * F1) * (L3 + L4 + ka * F3)
             + Kpw * (L3 + L4 + ka * F3) * (L1 + kc * F1))
  = S_kin + a * (KDD * L1^2
             + KDt * L1 * L2
             + KtD * L2 * L1
             + Ktt * L2^2
             + Kpp * L3^2
             + Kpp * L3 * L4
             + Kpp * L4 * L3
             + Kpp * L4^2
             + (Kwp * L1 * (L3 + L4) + Kpw * (L3 + L4) * L1)
             + kc * (2 * KDD * F1 * L1 + (KDt + KtD) * F1 * L2 + (Kwp + Kpw) * F1 * (L3 + L4))
             + ka * (2 * Kpp * F3 * (L3 + L4) + (Kwp + Kpw) * F3 * L1)
             + kc^2 * (KDD * F1^2)
             + kc * ka * ((Kwp + Kpw) * F1 * F3)
             + ka^2 * (Kpp * F3^2))
  /\ (qww * (kc * Gw)^2
   + qwp * (kc * Gw) * (ka * Gpi)
   + qpw * (ka * Gpi) * (kc * Gw)
   + qpp * (ka * Gpi)^2
   + qwm * (kc * Gw) * (kmu * Gmu)
   + qmw * (kmu * Gmu) * (kc * Gw)
   + qpm * (ka * Gpi) * (kmu * Gmu)
   + qmp * (kmu * Gmu) * (ka * Gpi)
   + qmm * (kmu * Gmu)^2
   = kc^2 * qww * Gw^2
   + kc * ka * (qwp + qpw) * Gw * Gpi
   + ka^2 * qpp * Gpi^2
   + kc * kmu * (qwm + qmw) * Gw * Gmu
   + ka * kmu * (qpm + qmp) * Gpi * Gmu
   + kmu^2 * qmm * Gmu^2).
Proof.
  intros.
  split; ring.
Qed.
