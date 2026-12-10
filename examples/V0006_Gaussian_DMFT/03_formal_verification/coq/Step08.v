From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0006_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R),
    Hdd * Htt - Hdt * Hdt <> 0 ->
    forall (xhatw xhatp xhatm xnextw xnextp xnextm xnw xnp xnm
            driftw driftp driftm zetaw zetap zetam : R),
      (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt * Hdt))
       + utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt * Hdt))
       = (Htt * uD * uD - 2 * Hdt * uD * utau + Hdd * utau * utau)
         / (Hdd * Htt - Hdt * Hdt))
      /\
      (xhatw * (xnextw - xnw) + xhatp * (xnextp - xnp)
       + xhatm * (xnextm - xnm)
       - xhatw * driftw - xhatp * driftp - xhatm * driftm
       - xhatw * zetaw - xhatp * zetap - xhatm * zetam
       =
       xhatw * (xnextw - (xnw + driftw + zetaw))
       + xhatp * (xnextp - (xnp + driftp + zetap))
       + xhatm * (xnextm - (xnm + driftm + zetam))).
Proof.
  intros Hdd Hdt Htt uD utau Hdet
         xhatw xhatp xhatm xnextw xnextp xnextm xnw xnp xnm
         driftw driftp driftm zetaw zetap zetam.
  split.
  - field; try exact Hdet; lra.
  - ring.
Qed.
