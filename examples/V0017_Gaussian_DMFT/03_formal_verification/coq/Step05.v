From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0017_step05_grouped_order_parameters :
  forall (half K11 K12 K13 K22 K23 K33 Fw Fp Fmu
          hD hT Ww Wpi Wmu w z kc ka Gw Gp
          Bww Bwp Bpp : R),
    Fw = kc * Gw ->
    Fp = ka * Gp ->
    Fmu = 0 ->
    ( - half *
        (K11 * (- Fw * Ww + hD * w) ^ 2
         + 2 * K12 * (- Fw * Ww + hD * w) * (- Fp * Wpi + hT * z)
         + 2 * K13 * (- Fw * Ww + hD * w) * (- Fmu * Wmu)
         + K22 * (- Fp * Wpi + hT * z) ^ 2
         + 2 * K23 * (- Fp * Wpi + hT * z) * (- Fmu * Wmu)
         + K33 * (- Fmu * Wmu) ^ 2)
      =
      - half *
        ((K11 * Fw ^ 2) * Ww ^ 2
         + (K22 * Fp ^ 2) * Wpi ^ 2
         + (K33 * Fmu ^ 2) * Wmu ^ 2
         + 2 * (K12 * Fw * Fp) * Ww * Wpi
         + 2 * (K13 * Fw * Fmu) * Ww * Wmu
         + 2 * (K23 * Fp * Fmu) * Wpi * Wmu
         + 2 * (- K11 * Fw * hD) * Ww * w
         + 2 * (- K12 * Fw * hT) * Ww * z
         + 2 * (- K12 * hD * Fp) * Wpi * w
         + 2 * (- K22 * Fp * hT) * Wpi * z
         + 2 * (- K13 * hD * Fmu) * Wmu * w
         + 2 * (- K23 * hT * Fmu) * Wmu * z
         + (K11 * hD ^ 2) * w ^ 2
         + 2 * (K12 * hD * hT) * w * z
         + (K22 * hT ^ 2) * z ^ 2))
    /\
    (K11 * Fw ^ 2 = kc ^ 2 * (K11 * Gw ^ 2))
    /\
    (K22 * Fp ^ 2 = ka ^ 2 * (K22 * Gp ^ 2))
    /\
    (K33 * Fmu ^ 2 = 0)
    /\
    (K12 * Fw * Fp = kc * ka * (K12 * Gw * Gp))
    /\
    (K13 * Fw * Fmu = 0)
    /\
    (K23 * Fp * Fmu = 0)
    /\
    (Bww * Fw ^ 2 + 2 * Bwp * Fw * Fp + Bpp * Fp ^ 2
       =
     kc ^ 2 * Bww * Gw ^ 2
       + 2 * kc * ka * Bwp * Gw * Gp
       + ka ^ 2 * Bpp * Gp ^ 2).
Proof.
  intros half K11 K12 K13 K22 K23 K33 Fw Fp Fmu
         hD hT Ww Wpi Wmu w z kc ka Gw Gp
         Bww Bwp Bpp Hfw Hfp Hfmu.
  subst Fw.
  subst Fp.
  subst Fmu.
  repeat split; ring.
Qed.
