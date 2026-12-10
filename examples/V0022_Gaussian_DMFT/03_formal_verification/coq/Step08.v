From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0022_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau
          Xhatw Xnextw Xw Driftw zetaw
          Xhatpi Xnextpi Xpi Driftpi zetapi
          Xhatmu Xnextmu Xmu Driftmu zetamu : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    and
      ((Htt / (Hdd * Htt - Hdt ^ 2)) * (uD * uD)
       - (Hdt / (Hdd * Htt - Hdt ^ 2)) * (uD * utau)
       - (Hdt / (Hdd * Htt - Hdt ^ 2)) * (utau * uD)
       + (Hdd / (Hdd * Htt - Hdt ^ 2)) * (utau * utau)
       = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
         / (Hdd * Htt - Hdt ^ 2))
      (Xhatw * (Xnextw - Xw) - Xhatw * Driftw - Xhatw * zetaw
       + Xhatpi * (Xnextpi - Xpi) - Xhatpi * Driftpi - Xhatpi * zetapi
       + Xhatmu * (Xnextmu - Xmu) - Xhatmu * Driftmu - Xhatmu * zetamu
       =
       Xhatw * (Xnextw - (Xw + Driftw + zetaw))
       + Xhatpi * (Xnextpi - (Xpi + Driftpi + zetapi))
       + Xhatmu * (Xnextmu - (Xmu + Driftmu + zetamu))).
Proof.
  intros.
  split.
  - field; (intro Hd0; apply H; nra).
  - ring.
Qed.
