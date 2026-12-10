From Coq Require Import Reals Lra.
Open Scope R_scope.

Definition HDD (hD1 hD2 : R) : R := hD1 ^ 2 + hD2 ^ 2.

Definition HDt (hD1 hD2 ht1 ht2 : R) : R := hD1 * ht1 + hD2 * ht2.

Definition Htt (ht1 ht2 : R) : R := ht1 ^ 2 + ht2 ^ 2.

Definition Scompact (hD1 hD2 ht1 ht2 fwD fwt fpD fpt : R) : R :=
  (2 * fwD ^ 2 + fwt ^ 2 + fpD ^ 2) * HDD hD1 hD2 +
  2 * (fwD * fpD + fwt * fpt + fwD * fwt + fpD * fpt) * HDt hD1 hD2 ht1 ht2 +
  (fpD ^ 2 + 2 * fpt ^ 2 + fwt ^ 2) * Htt ht1 ht2.

Definition Sgrouped (hD1 hD2 ht1 ht2 fwD fwt fpD fpt : R) : R :=
  HDD hD1 hD2 * (fwD ^ 2 + fwt ^ 2) +
  2 * HDt hD1 hD2 ht1 ht2 * (fwD * fpD + fwt * fpt) +
  Htt ht1 ht2 * (fpD ^ 2 + fpt ^ 2) +
  HDD hD1 hD2 * (fwD ^ 2 + fpD ^ 2) +
  2 * HDt hD1 hD2 ht1 ht2 * (fwD * fwt + fpD * fpt) +
  Htt ht1 ht2 * (fwt ^ 2 + fpt ^ 2).

Definition NoiseRaw (Fw Fpi Fmu : R) : R :=
  Fw ^ 2 + 2 * Fw * Fpi + 2 * Fw * Fmu + Fpi ^ 2 + 2 * Fpi * Fmu + Fmu ^ 2.

Definition NoiseGrouped (Qww Qwp Qpp Qwm Qpm Qmm : R) : R :=
  Qww + 2 * Qwp + 2 * Qwm + Qpp + 2 * Qpm + Qmm.

Theorem v0019_step05_grouped_order_parameters :
  forall (hD1 hD2 ht1 ht2 fwD fwt fpD fpt
          kc ka km Gw Gpi Gmu : R),
    Scompact hD1 hD2 ht1 ht2 fwD fwt fpD fpt =
      Sgrouped hD1 hD2 ht1 ht2 fwD fwt fpD fpt /\
    NoiseRaw (kc * Gw) (ka * Gpi) (km * Gmu) =
      NoiseGrouped
        (kc ^ 2 * (Gw * Gw))
        (kc * ka * (Gw * Gpi))
        (ka ^ 2 * (Gpi * Gpi))
        (kc * km * (Gw * Gmu))
        (ka * km * (Gpi * Gmu))
        (km ^ 2 * (Gmu * Gmu)).
Proof.
  intros hD1 hD2 ht1 ht2 fwD fwt fpD fpt kc ka km Gw Gpi Gmu.
  split.
  - unfold Scompact, Sgrouped, HDD, HDt, Htt.
    ring.
  - unfold NoiseRaw, NoiseGrouped.
    ring.
Qed.
