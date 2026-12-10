From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0029_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (Xw Xpi Xmu Xnextw Xnextpi Xnextmu
          Xhatw Xhatpi Xhatmu Driftw Driftpi Driftmu
          Zetaw Zetapi Zetamu : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (((Htt / (Hdd * Htt - Hdt ^ 2)) * uD ^ 2
      + 2 * ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * uD * utau
      + (Hdd / (Hdd * Htt - Hdt ^ 2)) * utau ^ 2
      = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
        / (Hdd * Htt - Hdt ^ 2))
     /\
     (Xhatw * (Xnextw - Xw) + Xhatpi * (Xnextpi - Xpi)
      + Xhatmu * (Xnextmu - Xmu)
      - Xhatw * Driftw - Xhatpi * Driftpi - Xhatmu * Driftmu
      - Xhatw * Zetaw - Xhatpi * Zetapi - Xhatmu * Zetamu
      =
      Xhatw * (Xnextw - (Xw + Driftw + Zetaw))
      + Xhatpi * (Xnextpi - (Xpi + Driftpi + Zetapi))
      + Xhatmu * (Xnextmu - (Xmu + Driftmu + Zetamu)))).
Proof.
  intros Hdd Hdt Htt uD utau
         Xw Xpi Xmu Xnextw Xnextpi Xnextmu
         Xhatw Xhatpi Xhatmu Driftw Driftpi Driftmu
         Zetaw Zetapi Zetamu Hdet.
  split.
  - field. exact Hdet.
  - ring.
Qed.
