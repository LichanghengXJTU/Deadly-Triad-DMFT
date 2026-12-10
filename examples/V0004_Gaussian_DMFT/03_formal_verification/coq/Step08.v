From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0004_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    forall (Xhatw Xnextw Xw Driftw zetaw
            Xhatpi Xnextpi Xpi Driftpi zetapi
            Xhatmu Xnextmu Xmu Driftmu zetamu
            Xhateta Xnexteta Xeta Drifteta zetaeta : R),
      (((Htt * uD + (- Hdt) * utau) * uD
        + ((- Hdt) * uD + Hdd * utau) * utau)
         / (Hdd * Htt - Hdt ^ 2)
       = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
         / (Hdd * Htt - Hdt ^ 2))
      /\
      ((Xhatw * (Xnextw - Xw) - Xhatw * Driftw - Xhatw * zetaw
        + Xhatpi * (Xnextpi - Xpi) - Xhatpi * Driftpi - Xhatpi * zetapi
        + Xhatmu * (Xnextmu - Xmu) - Xhatmu * Driftmu - Xhatmu * zetamu
        + Xhateta * (Xnexteta - Xeta) - Xhateta * Drifteta - Xhateta * zetaeta)
       =
       (Xhatw * (Xnextw - (Xw + Driftw + zetaw))
        + Xhatpi * (Xnextpi - (Xpi + Driftpi + zetapi))
        + Xhatmu * (Xnextmu - (Xmu + Driftmu + zetamu))
        + Xhateta * (Xnexteta - (Xeta + Drifteta + zetaeta)))).
Proof.
  intros Hdd Hdt Htt uD utau Hdet.
  intros Xhatw Xnextw Xw Driftw zetaw
         Xhatpi Xnextpi Xpi Driftpi zetapi
         Xhatmu Xnextmu Xmu Driftmu zetamu
         Xhateta Xnexteta Xeta Drifteta zetaeta.
  split.
  - replace ((Htt * uD + (- Hdt) * utau) * uD
             + ((- Hdt) * uD + Hdd * utau) * utau)
      with (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) by ring.
    reflexivity.
  - ring.
Qed.
