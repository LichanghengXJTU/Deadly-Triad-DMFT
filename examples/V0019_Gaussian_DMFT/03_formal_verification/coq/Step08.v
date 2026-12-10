From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0019_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (Xhatw Xnw Xnextw Driftw zetaw
          Xhatpi Xnpi Xnextpi Driftpi zetapi
          Xhatmu Xnmu Xnextmu Driftmu zetamu : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ((1 / 2) *
       (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((Hdd * utau - Hdt * uD) / (Hdd * Htt - Hdt ^ 2)))
     = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
       (2 * (Hdd * Htt - Hdt ^ 2))) /\
    (Xhatw * (Xnextw - Xnw) +
     Xhatpi * (Xnextpi - Xnpi) +
     Xhatmu * (Xnextmu - Xnmu) -
     Xhatw * Driftw - Xhatpi * Driftpi - Xhatmu * Driftmu -
     Xhatw * zetaw - Xhatpi * zetapi - Xhatmu * zetamu
     =
     Xhatw * (Xnextw - (Xnw + Driftw + zetaw)) +
     Xhatpi * (Xnextpi - (Xnpi + Driftpi + zetapi)) +
     Xhatmu * (Xnextmu - (Xnmu + Driftmu + zetamu))).
Proof.
  intros Hdd Hdt Htt uD utau Xhatw Xnw Xnextw Driftw zetaw
         Xhatpi Xnpi Xnextpi Driftpi zetapi
         Xhatmu Xnmu Xnextmu Driftmu zetamu Hdet.
  repeat split.
  - field; repeat split; try lra; try nra.
  - ring.
Qed.
