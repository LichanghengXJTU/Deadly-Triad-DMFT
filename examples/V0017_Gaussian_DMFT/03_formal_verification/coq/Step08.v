From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0017_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R),
  Hdd * Htt - Hdt * Hdt <> 0 ->
  ((Htt / (Hdd * Htt - Hdt * Hdt)) * (uD * uD)
   + ((- Hdt) / (Hdd * Htt - Hdt * Hdt)) * (uD * utau)
   + ((- Hdt) / (Hdd * Htt - Hdt * Hdt)) * (utau * uD)
   + (Hdd / (Hdd * Htt - Hdt * Hdt)) * (utau * utau)
   =
   (Htt * uD * uD - 2 * Hdt * uD * utau + Hdd * utau * utau)
     / (Hdd * Htt - Hdt * Hdt))
  /\
  (forall (Xhatw Xhatpi Xhatmu Xnextw Xnextpi Xnextmu
           Xnw Xnpi Xnmu Driftw Driftpi Driftmu zetaw zetapi zetamu : R),
    Xhatw * (Xnextw - Xnw)
    + Xhatpi * (Xnextpi - Xnpi)
    + Xhatmu * (Xnextmu - Xnmu)
    - Xhatw * Driftw
    - Xhatpi * Driftpi
    - Xhatmu * Driftmu
    - Xhatw * zetaw
    - Xhatpi * zetapi
    - Xhatmu * zetamu
    =
    Xhatw * (Xnextw - (Xnw + Driftw + zetaw))
    + Xhatpi * (Xnextpi - (Xnpi + Driftpi + zetapi))
    + Xhatmu * (Xnextmu - (Xnmu + Driftmu + zetamu))).
Proof.
  intros Hdd Hdt Htt uD utau Hdet.
  split.
  - field; nra.
  - intros Xhatw Xhatpi Xhatmu Xnextw Xnextpi Xnextmu
           Xnw Xnpi Xnmu Driftw Driftpi Driftmu zetaw zetapi zetamu.
    ring.
Qed.
