From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0008_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau
          Xhatw Xhatpi Xhatmu Xhateta
          Xnextw Xnextpi Xnextmu Xnexteta
          Xnw Xnpi Xnmu Xneta
          Driftw Driftpi Driftmu Drifteta
          zetaw zetapi zetamu zetaeta : R),
    Hdd * Htt - Hdt * Hdt <> 0 ->
    (Hdd * (Htt / (Hdd * Htt - Hdt * Hdt))
      + Hdt * ((- Hdt) / (Hdd * Htt - Hdt * Hdt)) = 1)
    /\
    (Hdd * ((- Hdt) / (Hdd * Htt - Hdt * Hdt))
      + Hdt * (Hdd / (Hdd * Htt - Hdt * Hdt)) = 0)
    /\
    ((Htt * uD * uD - 2 * Hdt * uD * utau + Hdd * utau * utau)
       / (Hdd * Htt - Hdt * Hdt)
     = (Htt / (Hdd * Htt - Hdt * Hdt)) * uD * uD
       + ((- Hdt) / (Hdd * Htt - Hdt * Hdt)) * uD * utau
       + ((- Hdt) / (Hdd * Htt - Hdt * Hdt)) * utau * uD
       + (Hdd / (Hdd * Htt - Hdt * Hdt)) * utau * utau)
    /\
    (Xhatw * (Xnextw - Xnw - Driftw - zetaw)
      + Xhatpi * (Xnextpi - Xnpi - Driftpi - zetapi)
      + Xhatmu * (Xnextmu - Xnmu - Driftmu - zetamu)
      + Xhateta * (Xnexteta - Xneta - Drifteta - zetaeta)
     =
     Xhatw * (Xnextw - (Xnw + Driftw + zetaw))
      + Xhatpi * (Xnextpi - (Xnpi + Driftpi + zetapi))
      + Xhatmu * (Xnextmu - (Xnmu + Driftmu + zetamu))
      + Xhateta * (Xnexteta - (Xneta + Drifteta + zetaeta))).
Proof.
  intros Hdd Hdt Htt uD utau
         Xhatw Xhatpi Xhatmu Xhateta
         Xnextw Xnextpi Xnextmu Xnexteta
         Xnw Xnpi Xnmu Xneta
         Driftw Driftpi Driftmu Drifteta
         zetaw zetapi zetamu zetaeta Hdet.
  repeat split.
  - field; try assumption; try lra; try ring.
  - field; try assumption; try lra; try ring.
  - field; try assumption; try lra; try ring.
  - ring.
Qed.
