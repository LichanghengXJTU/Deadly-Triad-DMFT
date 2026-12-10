From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0002_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau Xw Xpi Xmu Xnextw Xnextpi Xnextmu
          Driftw Driftpi Driftmu zetaw zetapi zetamu
          Xhatw Xhatpi Xhatmu : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (uD * ((1 / (Hdd * Htt - Hdt ^ 2)) * (Htt * uD + (- Hdt) * utau))
       + utau * ((1 / (Hdd * Htt - Hdt ^ 2)) * ((- Hdt) * uD + Hdd * utau))
     = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
       / (Hdd * Htt - Hdt ^ 2))
    /\
    ((Xhatw * (Xnextw - Xw) + Xhatpi * (Xnextpi - Xpi)
        + Xhatmu * (Xnextmu - Xmu))
       - (Xhatw * Driftw + Xhatpi * Driftpi + Xhatmu * Driftmu)
       - (Xhatw * zetaw + Xhatpi * zetapi + Xhatmu * zetamu)
     = Xhatw * (Xnextw - (Xw + Driftw + zetaw))
       + Xhatpi * (Xnextpi - (Xpi + Driftpi + zetapi))
       + Xhatmu * (Xnextmu - (Xmu + Driftmu + zetamu))).
Proof.
  intros.
  split.
  - unfold Rdiv. ring.
  - ring.
Qed.
