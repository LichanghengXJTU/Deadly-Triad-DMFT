From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

(* Step 8: 2x2 inverse quadratic form and post-HST phase grouping. *)
Theorem v0010_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (Xw Xpi Xmu Xnextw Xnextpi Xnextmu : R)
         (Driftw Driftpi Driftmu zetaw zetapi zetamu : R)
         (Xhatw Xhatpi Xhatmu : R),
    Hdd * Htt - Hdt * Hdt <> 0 ->
    ( uD * ((Htt / (Hdd * Htt - Hdt * Hdt)) * uD
            + (- Hdt / (Hdd * Htt - Hdt * Hdt)) * utau)
      + utau * ((- Hdt / (Hdd * Htt - Hdt * Hdt)) * uD
                + (Hdd / (Hdd * Htt - Hdt * Hdt)) * utau)
      = (Htt * uD * uD - 2 * Hdt * uD * utau + Hdd * utau * utau)
        / (Hdd * Htt - Hdt * Hdt) )
    /\
    ( Xhatw * (Xnextw - Xw) + Xhatpi * (Xnextpi - Xpi) + Xhatmu * (Xnextmu - Xmu)
      - Xhatw * Driftw - Xhatpi * Driftpi - Xhatmu * Driftmu
      - Xhatw * zetaw - Xhatpi * zetapi - Xhatmu * zetamu
      =
      Xhatw * (Xnextw - (Xw + Driftw + zetaw))
      + Xhatpi * (Xnextpi - (Xpi + Driftpi + zetapi))
      + Xhatmu * (Xnextmu - (Xmu + Driftmu + zetamu)) ).
Proof.
  intros Hdd Hdt Htt uD utau
         Xw Xpi Xmu Xnextw Xnextpi Xnextmu
         Driftw Driftpi Driftmu zetaw zetapi zetamu
         Xhatw Xhatpi Xhatmu Hdet.
  split.
  - field; assumption.
  - ring.
Qed.
