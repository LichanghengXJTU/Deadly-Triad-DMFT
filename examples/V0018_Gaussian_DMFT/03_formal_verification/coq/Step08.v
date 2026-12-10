From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0018_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau yD ytau
          Xw Xpi Xmu Xnextw Xnextpi Xnextmu
          Xhatw Xhatpi Xhatmu Driftw Driftpi Driftmu
          zetaw zetapi zetamu : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (Hdd * (Htt / (Hdd * Htt - Hdt ^ 2))
       + Hdt * ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) = 1)
    /\
    (Hdd * ((- Hdt) / (Hdd * Htt - Hdt ^ 2))
       + Hdt * (Hdd / (Hdd * Htt - Hdt ^ 2)) = 0)
    /\
    (Hdt * (Htt / (Hdd * Htt - Hdt ^ 2))
       + Htt * ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) = 0)
    /\
    (Hdt * ((- Hdt) / (Hdd * Htt - Hdt ^ 2))
       + Htt * (Hdd / (Hdd * Htt - Hdt ^ 2)) = 1)
    /\
    ((Htt / (Hdd * Htt - Hdt ^ 2)) * uD * uD
       + ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * uD * utau
       + ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * utau * uD
       + (Hdd / (Hdd * Htt - Hdt ^ 2)) * utau * utau
       = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
         / (Hdd * Htt - Hdt ^ 2))
    /\
    ((Htt / (Hdd * Htt - Hdt ^ 2)) * (uD - yD) * (uD - yD)
       + ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * (uD - yD) * (utau - ytau)
       + ((- Hdt) / (Hdd * Htt - Hdt ^ 2)) * (utau - ytau) * (uD - yD)
       + (Hdd / (Hdd * Htt - Hdt ^ 2)) * (utau - ytau) * (utau - ytau)
       = (Htt * (uD - yD) ^ 2
          - 2 * Hdt * (uD - yD) * (utau - ytau)
          + Hdd * (utau - ytau) ^ 2)
         / (Hdd * Htt - Hdt ^ 2))
    /\
    (Xhatw * (Xnextw - Xw) + Xhatpi * (Xnextpi - Xpi)
       + Xhatmu * (Xnextmu - Xmu)
       - Xhatw * Driftw - Xhatpi * Driftpi - Xhatmu * Driftmu
       - Xhatw * zetaw - Xhatpi * zetapi - Xhatmu * zetamu
     = Xhatw * (Xnextw - (Xw + Driftw + zetaw))
       + Xhatpi * (Xnextpi - (Xpi + Driftpi + zetapi))
       + Xhatmu * (Xnextmu - (Xmu + Driftmu + zetamu))).
Proof.
  intros.
  repeat split.
  - field; assumption.
  - field; assumption.
  - field; assumption.
  - field; assumption.
  - field; assumption.
  - field; assumption.
  - ring.
Qed.
