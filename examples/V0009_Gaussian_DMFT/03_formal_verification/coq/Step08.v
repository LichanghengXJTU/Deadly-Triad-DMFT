From Coq Require Import Reals Lra.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0009_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (Xhatw Xhatpi Xhatmu : R)
         (Xw Xpi Xmu Xnextw Xnextpi Xnextmu : R)
         (Driftw Driftpi Driftmu zetaw zetapi zetamu : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ((Htt * uD * uD + (- Hdt) * uD * utau + (- Hdt) * utau * uD
        + Hdd * utau * utau) / (Hdd * Htt - Hdt ^ 2)
     =
     (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
       / (Hdd * Htt - Hdt ^ 2))
    /\
    (Xhatw * (Xnextw - Xw - Driftw - zetaw)
       + Xhatpi * (Xnextpi - Xpi - Driftpi - zetapi)
       + Xhatmu * (Xnextmu - Xmu - Driftmu - zetamu)
     =
     Xhatw * (Xnextw - (Xw + Driftw + zetaw))
       + Xhatpi * (Xnextpi - (Xpi + Driftpi + zetapi))
       + Xhatmu * (Xnextmu - (Xmu + Driftmu + zetamu))).
Proof.
  intros Hdd Hdt Htt uD utau Xhatw Xhatpi Xhatmu
         Xw Xpi Xmu Xnextw Xnextpi Xnextmu
         Driftw Driftpi Driftmu zetaw zetapi zetamu Hdet.
  repeat split.
  - assert (Hnum :
        Htt * uD * uD + (- Hdt) * uD * utau + (- Hdt) * utau * uD
          + Hdd * utau * utau
        = Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2).
    { ring. }
    rewrite Hnum.
    reflexivity.
  - ring.
Qed.
