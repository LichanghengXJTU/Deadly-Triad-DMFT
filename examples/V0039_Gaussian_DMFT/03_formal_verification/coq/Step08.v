From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0039_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau yD ytau : R)
         (Xw Xpi Xmu Xeta : R)
         (Xnextw Xnextpi Xnextmu Xnexteta : R)
         (Xhatw Xhatpi Xhatmu Xhateta : R)
         (Driftw Driftpi Driftmu Drifteta : R)
         (zetaw zetapi zetamu zetaeta : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ((uD * (Htt * uD - Hdt * utau) + utau * (Hdd * utau - Hdt * uD))
       / (Hdd * Htt - Hdt ^ 2)
     =
     (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
       / (Hdd * Htt - Hdt ^ 2))
    /\
    (Xhatw * (Xnextw - Xw) + Xhatpi * (Xnextpi - Xpi)
       + Xhatmu * (Xnextmu - Xmu) + Xhateta * (Xnexteta - Xeta)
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
  - replace (uD * (Htt * uD - Hdt * utau) + utau * (Hdd * utau - Hdt * uD))
        with (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) by ring.
    reflexivity.
  - ring.
Qed.
