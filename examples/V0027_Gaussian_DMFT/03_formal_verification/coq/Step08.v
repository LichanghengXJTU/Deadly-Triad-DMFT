From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0027_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (xw xp xm xw0 xp0 xm0 xw1 xp1 xm1
          dw dp dm zw zp zm : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    and
      ((1 / 2) *
        (uD * ((Htt / (Hdd * Htt - Hdt ^ 2)) * uD +
               (-(Hdt / (Hdd * Htt - Hdt ^ 2))) * utau) +
         utau * ((-(Hdt / (Hdd * Htt - Hdt ^ 2))) * uD +
                 (Hdd / (Hdd * Htt - Hdt ^ 2)) * utau))
       =
       (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
       (2 * (Hdd * Htt - Hdt ^ 2)))
      (xw * (xw1 - xw0) - xw * dw - xw * zw +
       xp * (xp1 - xp0) - xp * dp - xp * zp +
       xm * (xm1 - xm0) - xm * dm - xm * zm
       =
       xw * (xw1 - (xw0 + dw + zw)) +
       xp * (xp1 - (xp0 + dp + zp)) +
       xm * (xm1 - (xm0 + dm + zm))).
Proof.
  intros Hdd Hdt Htt uD utau xw xp xm xw0 xp0 xm0 xw1 xp1 xm1
         dw dp dm zw zp zm Hdet.
  split.
  - assert (Htwo : 2 * (Hdd * Htt - Hdt ^ 2) <> 0)
      by (intro H; apply Hdet; nra).
    field; try assumption; lra.
  - ring.
Qed.
