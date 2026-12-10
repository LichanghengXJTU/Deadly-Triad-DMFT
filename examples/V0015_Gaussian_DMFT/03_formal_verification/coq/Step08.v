From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0015_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (Xw Xpi Xmu Xeta Xnextw Xnextpi Xnextmu Xnexteta : R)
         (Driftw Driftpi Driftmu Drifteta : R)
         (zetaw zetapi zetamu zetaeta : R)
         (Xhatw Xhatpi Xhatmu Xhateta : R),
    (Hdd * Htt - Hdt * Hdt <> 0 ->
      (Htt / (Hdd * Htt - Hdt * Hdt)) * uD * uD
      + ((- Hdt) / (Hdd * Htt - Hdt * Hdt)) * uD * utau
      + ((- Hdt) / (Hdd * Htt - Hdt * Hdt)) * utau * uD
      + (Hdd / (Hdd * Htt - Hdt * Hdt)) * utau * utau
      =
      (Htt * (uD * uD) - 2 * Hdt * uD * utau + Hdd * (utau * utau))
        / (Hdd * Htt - Hdt * Hdt))
    /\
    (Xhatw * (Xnextw - Xw)
     + Xhatpi * (Xnextpi - Xpi)
     + Xhatmu * (Xnextmu - Xmu)
     + Xhateta * (Xnexteta - Xeta)
     - (Xhatw * Driftw + Xhatpi * Driftpi + Xhatmu * Driftmu + Xhateta * Drifteta)
     - (Xhatw * zetaw + Xhatpi * zetapi + Xhatmu * zetamu + Xhateta * zetaeta)
     =
     Xhatw * (Xnextw - (Xw + Driftw + zetaw))
     + Xhatpi * (Xnextpi - (Xpi + Driftpi + zetapi))
     + Xhatmu * (Xnextmu - (Xmu + Driftmu + zetamu))
     + Xhateta * (Xnexteta - (Xeta + Drifteta + zetaeta))).
Proof.
  intros.
  split.
  - intros HD.
    field; repeat split; try exact HD; lra.
  - ring.
Qed.
