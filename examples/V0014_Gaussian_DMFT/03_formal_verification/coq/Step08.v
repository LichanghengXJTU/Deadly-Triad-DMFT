From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0014_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (Xw Xp Xm Xe Xnextw Xnextp Xnextm Xnexte
          Xhatw Xhatp Xhatm Xhate
          Driftw Driftp Driftm Drifte
          zetaw zetap zetam zetae : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ( ( (Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2) ) * uD
      + ( ((- Hdt) * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2) ) * utau
      =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
        / (Hdd * Htt - Hdt ^ 2) )
    /\
    ( Xhatw * (Xnextw - (Xw + Driftw + zetaw))
      + Xhatp * (Xnextp - (Xp + Driftp + zetap))
      + Xhatm * (Xnextm - (Xm + Driftm + zetam))
      + Xhate * (Xnexte - (Xe + Drifte + zetae))
      =
      (Xhatw * (Xnextw - Xw) + Xhatp * (Xnextp - Xp)
       + Xhatm * (Xnextm - Xm) + Xhate * (Xnexte - Xe))
      - (Xhatw * Driftw + Xhatp * Driftp
         + Xhatm * Driftm + Xhate * Drifte)
      - (Xhatw * zetaw + Xhatp * zetap
         + Xhatm * zetam + Xhate * zetae) ).
Proof.
  intros Hdd Hdt Htt uD utau
         Xw Xp Xm Xe Xnextw Xnextp Xnextm Xnexte
         Xhatw Xhatp Xhatm Xhate
         Driftw Driftp Driftm Drifte
         zetaw zetap zetam zetae Hdet.
  split.
  - field; try exact Hdet; lra.
  - ring.
Qed.
