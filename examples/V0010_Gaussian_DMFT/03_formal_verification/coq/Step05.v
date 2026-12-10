From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0010_step05_grouped_order_parameters :
  forall
    (K11 K12 K13 K14 K15 K22 K23 K24 K25 K33 K34 K35 K44 K45 K55 : R)
    (D T Gw Gpi Gmu kw kpi kmu : R)
    (QwwRaw QwpRaw QppRaw : R)
    (fstar k0 qbarww qbarwpi qbarpipi : R),
    ( (- (1 / 2)) *
      ( K11 * D * D + 2 * K12 * D * T + K22 * T * T
        + 2 * K13 * D * (kw * Gw) + 2 * K14 * D * (kpi * Gpi)
        + 2 * K15 * D * (kmu * Gmu)
        + 2 * K23 * T * (kw * Gw) + 2 * K24 * T * (kpi * Gpi)
        + 2 * K25 * T * (kmu * Gmu)
        + K33 * (kw * Gw) * (kw * Gw)
        + 2 * K34 * (kw * Gw) * (kpi * Gpi)
        + 2 * K35 * (kw * Gw) * (kmu * Gmu)
        + K44 * (kpi * Gpi) * (kpi * Gpi)
        + 2 * K45 * (kpi * Gpi) * (kmu * Gmu)
        + K55 * (kmu * Gmu) * (kmu * Gmu) )
      =
      (- (1 / 2)) *
      ( K11 * D * D + 2 * K12 * D * T + K22 * T * T
        + 2 * (kw * K13) * D * Gw + 2 * (kpi * K14) * D * Gpi
        + 2 * (kmu * K15) * D * Gmu
        + 2 * (kw * K23) * T * Gw + 2 * (kpi * K24) * T * Gpi
        + 2 * (kmu * K25) * T * Gmu
        + (kw * kw * K33) * Gw * Gw
        + 2 * (kw * kpi * K34) * Gw * Gpi
        + 2 * (kw * kmu * K35) * Gw * Gmu
        + (kpi * kpi * K44) * Gpi * Gpi
        + 2 * (kpi * kmu * K45) * Gpi * Gmu
        + (kmu * kmu * K55) * Gmu * Gmu ) )
    /\ ( ( (- (1 / 2)) *
           ( QwwRaw * (kw * Gw) * (kw * Gw)
             + 2 * QwpRaw * (kw * Gw) * (kpi * Gpi)
             + QppRaw * (kpi * Gpi) * (kpi * Gpi) )
           =
           (- (1 / 2)) *
           ( (kw * kw * QwwRaw) * Gw * Gw
             + 2 * (kw * kpi * QwpRaw) * Gw * Gpi
             + (kpi * kpi * QppRaw) * Gpi * Gpi ) )
         /\ ( ( (- (1 / 2)) *
                ( qbarww * (fstar * Gw) * (fstar * Gw)
                  + 2 * qbarwpi * (fstar * Gw) * (k0 * Gpi)
                  + qbarpipi * (k0 * Gpi) * (k0 * Gpi) )
                =
                (- (1 / 2)) *
                ( (fstar * fstar * qbarww) * Gw * Gw
                  + 2 * (fstar * k0 * qbarwpi) * Gw * Gpi
                  + (k0 * k0 * qbarpipi) * Gpi * Gpi ) )
              /\ ( kmu = 0 ->
                   ( (kmu * K15 * D * Gmu = 0)
                     /\ ( (kmu * K25 * T * Gmu = 0)
                          /\ ( (kw * kmu * K35 * Gw * Gmu = 0)
                               /\ ( (kpi * kmu * K45 * Gpi * Gmu = 0)
                                    /\ (kmu * kmu * K55 * Gmu * Gmu = 0) ) ) ) ) ) ) ).
Proof.
  intros.
  split.
  - replace
      (K11 * D * D + 2 * K12 * D * T + K22 * T * T
       + 2 * K13 * D * (kw * Gw) + 2 * K14 * D * (kpi * Gpi)
       + 2 * K15 * D * (kmu * Gmu)
       + 2 * K23 * T * (kw * Gw) + 2 * K24 * T * (kpi * Gpi)
       + 2 * K25 * T * (kmu * Gmu)
       + K33 * (kw * Gw) * (kw * Gw)
       + 2 * K34 * (kw * Gw) * (kpi * Gpi)
       + 2 * K35 * (kw * Gw) * (kmu * Gmu)
       + K44 * (kpi * Gpi) * (kpi * Gpi)
       + 2 * K45 * (kpi * Gpi) * (kmu * Gmu)
       + K55 * (kmu * Gmu) * (kmu * Gmu))
    with
      (K11 * D * D + 2 * K12 * D * T + K22 * T * T
       + 2 * (kw * K13) * D * Gw + 2 * (kpi * K14) * D * Gpi
       + 2 * (kmu * K15) * D * Gmu
       + 2 * (kw * K23) * T * Gw + 2 * (kpi * K24) * T * Gpi
       + 2 * (kmu * K25) * T * Gmu
       + (kw * kw * K33) * Gw * Gw
       + 2 * (kw * kpi * K34) * Gw * Gpi
       + 2 * (kw * kmu * K35) * Gw * Gmu
       + (kpi * kpi * K44) * Gpi * Gpi
       + 2 * (kpi * kmu * K45) * Gpi * Gmu
       + (kmu * kmu * K55) * Gmu * Gmu) by ring.
    reflexivity.
  - split.
    + replace
        (QwwRaw * (kw * Gw) * (kw * Gw)
         + 2 * QwpRaw * (kw * Gw) * (kpi * Gpi)
         + QppRaw * (kpi * Gpi) * (kpi * Gpi))
      with
        ((kw * kw * QwwRaw) * Gw * Gw
         + 2 * (kw * kpi * QwpRaw) * Gw * Gpi
         + (kpi * kpi * QppRaw) * Gpi * Gpi) by ring.
      reflexivity.
    + split.
      * replace
          (qbarww * (fstar * Gw) * (fstar * Gw)
           + 2 * qbarwpi * (fstar * Gw) * (k0 * Gpi)
           + qbarpipi * (k0 * Gpi) * (k0 * Gpi))
        with
          ((fstar * fstar * qbarww) * Gw * Gw
           + 2 * (fstar * k0 * qbarwpi) * Gw * Gpi
           + (k0 * k0 * qbarpipi) * Gpi * Gpi) by ring.
        reflexivity.
      * intros Hkmu.
        rewrite Hkmu.
        split; [ ring | split; [ ring | split; [ ring | split; [ ring | ring ] ] ] ].
Qed.
