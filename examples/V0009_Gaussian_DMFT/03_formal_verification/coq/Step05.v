From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0009_step05_grouped_order_parameters :
  forall (W P M What Phat Mhat D1 T1 Kwp Kwm Kpm Fw Fp Fm : R),
    (- (Rinv 2)) *
      ((D1 * W - Fw * What) ^ 2
       + (- T1 * (P - M) - Fp * Phat) ^ 2
       + (- Fm * Mhat) ^ 2
       + 2 * Kwp * (D1 * W - Fw * What) * (- T1 * (P - M) - Fp * Phat)
       + 2 * Kwm * (D1 * W - Fw * What) * (- Fm * Mhat)
       + 2 * Kpm * (- T1 * (P - M) - Fp * Phat) * (- Fm * Mhat))
    =
    (- (Rinv 2)) *
      ((D1 ^ 2) * W ^ 2
       + (- 2 * Kwp * D1 * T1) * W * (P - M)
       + (T1 ^ 2) * (P - M) ^ 2
       + (- 2 * D1 * Fw) * W * What
       + (2 * Kwp * Fw * T1) * What * (P - M)
       + (- 2 * Kwp * D1 * Fp) * W * Phat
       + (2 * T1 * Fp) * (P - M) * Phat
       + (- 2 * Kwm * D1 * Fm) * W * Mhat
       + (2 * Kpm * T1 * Fm) * (P - M) * Mhat
       + (Fw ^ 2) * What ^ 2
       + (Fp ^ 2) * Phat ^ 2
       + (Fm ^ 2) * Mhat ^ 2
       + (2 * Kwp * Fw * Fp) * What * Phat
       + (2 * Kwm * Fw * Fm) * What * Mhat
       + (2 * Kpm * Fp * Fm) * Phat * Mhat)
    /\
    (forall (Aww App Amm Awp Awm Apm kc ka km Gw Gpi Gmu : R),
      (- (Rinv 2)) *
        (Aww * (kc * Gw) ^ 2 + App * (ka * Gpi) ^ 2 + Amm * (km * Gmu) ^ 2
         + 2 * Awp * (kc * Gw) * (ka * Gpi)
         + 2 * Awm * (kc * Gw) * (km * Gmu)
         + 2 * Apm * (ka * Gpi) * (km * Gmu))
      =
      (- (Rinv 2)) *
        (kc ^ 2 * (Aww * Gw ^ 2) + ka ^ 2 * (App * Gpi ^ 2) + km ^ 2 * (Amm * Gmu ^ 2)
         + 2 * kc * ka * (Awp * Gw * Gpi)
         + 2 * kc * km * (Awm * Gw * Gmu)
         + 2 * ka * km * (Apm * Gpi * Gmu)))
    /\
    (forall (Aww App Amm Awp Awm Apm f Gw Gpi Gmu : R),
      (- (Rinv 2)) *
        (Aww * (f * Gw) ^ 2 + App * Gpi ^ 2 + Amm * Gmu ^ 2
         + 2 * Awp * (f * Gw) * Gpi
         + 2 * Awm * (f * Gw) * Gmu
         + 2 * Apm * Gpi * Gmu)
      =
      (- (Rinv 2)) *
        (f ^ 2 * (Aww * Gw ^ 2) + App * Gpi ^ 2 + Amm * Gmu ^ 2
         + 2 * f * (Awp * Gw * Gpi)
         + 2 * f * (Awm * Gw * Gmu)
         + 2 * Apm * Gpi * Gmu)).
Proof.
  intros.
  repeat split.
  - ring.
  - intros.
    ring.
  - intros.
    ring.
Qed.
