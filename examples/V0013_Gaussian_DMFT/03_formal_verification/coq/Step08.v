From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0013_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (Xnw Xnpi Xnmu Xneta Xnextw Xnextpi Xnextmu Xnexteta : R)
         (Xhatw Xhatpi Xhatmu Xhateta Driftw Driftpi Driftmu Drieta
          zetaw zetapi zetamu zetaeta : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ((Htt / (Hdd * Htt - Hdt ^ 2)) * uD ^ 2
     + (- Hdt / (Hdd * Htt - Hdt ^ 2)) * uD * utau
     + (- Hdt / (Hdd * Htt - Hdt ^ 2)) * utau * uD
     + (Hdd / (Hdd * Htt - Hdt ^ 2)) * utau ^ 2
     = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
       / (Hdd * Htt - Hdt ^ 2))
    /\
    (Xhatw * (Xnextw - Xnw) - Xhatw * Driftw - Xhatw * zetaw
     + Xhatpi * (Xnextpi - Xnpi) - Xhatpi * Driftpi - Xhatpi * zetapi
     + Xhatmu * (Xnextmu - Xnmu) - Xhatmu * Driftmu - Xhatmu * zetamu
     + Xhateta * (Xnexteta - Xneta) - Xhateta * Drieta - Xhateta * zetaeta
     = Xhatw * (Xnextw - (Xnw + Driftw + zetaw))
       + Xhatpi * (Xnextpi - (Xnpi + Driftpi + zetapi))
       + Xhatmu * (Xnextmu - (Xnmu + Driftmu + zetamu))
       + Xhateta * (Xnexteta - (Xneta + Drieta + zetaeta))).
Proof.
  intros Hdd Hdt Htt uD utau.
  intros Xnw Xnpi Xnmu Xneta Xnextw Xnextpi Xnextmu Xnexteta.
  intros Xhatw Xhatpi Xhatmu Xhateta Driftw Driftpi Driftmu Drieta
         zetaw zetapi zetamu zetaeta Hdet.
  repeat split.
  - field; try exact Hdet; lra.
  - ring.
Qed.
