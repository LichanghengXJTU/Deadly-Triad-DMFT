From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0022_step05_grouped_order_parameters :
  forall (A G Fw Fp gamm xD xT : R)
         (K11 K12 K13 K22 K23 K33 : R)
         (kc ka Gw Gp Qww0 Qwp0 Qpp0 : R),
    (K11 * (xD * A + Fw) ^ 2
     + 2 * K12 * (xD * A + Fw) * (- gamm * xD * A)
     + 2 * K13 * (xD * A + Fw) * (xT * G + Fp)
     + K22 * (- gamm * xD * A) ^ 2
     + 2 * K23 * (- gamm * xD * A) * (xT * G + Fp)
     + K33 * (xT * G + Fp) ^ 2
     =
     (A ^ 2 * (K11 - 2 * gamm * K12 + gamm ^ 2 * K22)) * xD ^ 2
     + 2 * (A * G * (K13 - gamm * K23)) * xD * xT
     + (K33 * G ^ 2) * xT ^ 2
     + 2 * (A * Fw * (K11 - gamm * K12)) * xD
     + 2 * (G * Fw * K13) * xT
     + 2 * (A * Fp * (K13 - gamm * K23)) * xD
     + 2 * (G * Fp * K33) * xT
     + (K11 * Fw ^ 2) + 2 * (K13 * Fw * Fp) + (K33 * Fp ^ 2))
    /\
    (Qww0 * (kc * Gw) ^ 2
     + 2 * Qwp0 * (kc * Gw) * (ka * Gp)
     + Qpp0 * (ka * Gp) ^ 2
     =
     Qww0 * kc ^ 2 * Gw ^ 2
     + 2 * Qwp0 * kc * ka * Gw * Gp
     + Qpp0 * ka ^ 2 * Gp ^ 2).
Proof.
  intros.
  split.
  - ring.
  - ring.
Qed.
