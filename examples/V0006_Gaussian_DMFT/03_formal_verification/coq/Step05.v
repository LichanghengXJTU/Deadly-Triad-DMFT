From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0006_step05_grouped_order_parameters :
  forall (HDD HDt Htt UwD Uwt UpD Upt UmD Umt Qww Qwp Qpp Qwm Qpm Qmm
          zD zt Gw Gp Gm : R),
    (((- (1 / 2)) *
       (zD * (HDD * zD + HDt * zt + UwD * Gw + UpD * Gp + UmD * Gm) +
        zt * (HDt * zD + Htt * zt + Uwt * Gw + Upt * Gp + Umt * Gm) +
        Gw * (UwD * zD + Uwt * zt + Qww * Gw + Qwp * Gp + Qwm * Gm) +
        Gp * (UpD * zD + Upt * zt + Qwp * Gw + Qpp * Gp + Qpm * Gm) +
        Gm * (UmD * zD + Umt * zt + Qwm * Gw + Qpm * Gp + Qmm * Gm)))
     =
     ((- (1 / 2)) *
       (HDD * zD ^ 2 + 2 * HDt * zD * zt + Htt * zt ^ 2 +
        2 * UwD * Gw * zD + 2 * Uwt * Gw * zt +
        2 * UpD * Gp * zD + 2 * Upt * Gp * zt +
        2 * UmD * Gm * zD + 2 * Umt * Gm * zt +
        Qww * Gw ^ 2 + Qpp * Gp ^ 2 + Qmm * Gm ^ 2 +
        2 * Qwp * Gw * Gp + 2 * Qwm * Gw * Gm + 2 * Qpm * Gp * Gm))) /\
    (forall (kc ka km Qww0 Qwp0 Qpp0 Qwm0 Qpm0 Qmm0 Fw Fp Fm : R),
       Qww0 * (kc * Fw) ^ 2 + 2 * Qwp0 * (kc * Fw) * (ka * Fp) +
       Qpp0 * (ka * Fp) ^ 2 + Qmm0 * (km * Fm) ^ 2 +
       2 * Qwm0 * (kc * Fw) * (km * Fm) +
       2 * Qpm0 * (ka * Fp) * (km * Fm)
       =
       kc ^ 2 * Qww0 * Fw ^ 2 + 2 * kc * ka * Qwp0 * Fw * Fp +
       ka ^ 2 * Qpp0 * Fp ^ 2 + km ^ 2 * Qmm0 * Fm ^ 2 +
       2 * kc * km * Qwm0 * Fw * Fm +
       2 * ka * km * Qpm0 * Fp * Fm).
Proof.
  intros.
  split.
  - ring.
  - intros.
    ring.
Qed.
