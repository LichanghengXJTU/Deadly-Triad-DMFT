From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0011_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau yD ytau : R)
         (xw xpi xmu xnextw xnextpi xnextmu
          xhatw xhatpi xhatmu driftw driftpi driftmu
          zetaw zetapi zetamu : R),
    Hdd * Htt - Hdt * Hdt <> 0 ->
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt * Hdt)) +
     utau * ((Hdd * utau - Hdt * uD) / (Hdd * Htt - Hdt * Hdt)) =
     (Htt * uD * uD - 2 * Hdt * uD * utau + Hdd * utau * utau) /
       (Hdd * Htt - Hdt * Hdt)) /\
    (xhatw * (xnextw - xw) + xhatpi * (xnextpi - xpi) +
       xhatmu * (xnextmu - xmu)
       - (xhatw * driftw + xhatpi * driftpi + xhatmu * driftmu)
       - (xhatw * zetaw + xhatpi * zetapi + xhatmu * zetamu)
     =
     xhatw * (xnextw - (xw + driftw + zetaw)) +
     xhatpi * (xnextpi - (xpi + driftpi + zetapi)) +
     xhatmu * (xnextmu - (xmu + driftmu + zetamu))).
Proof.
  intros Hdd Hdt Htt uD utau yD ytau
         xw xpi xmu xnextw xnextpi xnextmu
         xhatw xhatpi xhatmu driftw driftpi driftmu
         zetaw zetapi zetamu Hdet.
  split.
  - field; exact Hdet.
  - ring.
Qed.
