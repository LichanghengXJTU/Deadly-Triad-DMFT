From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

(* This theorem combines the 2x2 HST completion identity
   eq17_traj_2d_fourier_hst_completion_of_squares with the post-HST
   linear-response phase grouping identity
   eq19_post_hst_linear_response_phase_grouping. *)

Theorem v0007_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (Xw Xpi Xmu Xnextw Xnextpi Xnextmu
          Driftw Driftpi Driftmu zetaw zetapi zetamu
          Xhatw Xhatpi Xhatmu : R),
    Hdd * Htt - Hdt * Hdt <> 0 ->
    ( uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt * Hdt))
      + utau * (((- Hdt) * uD + Hdd * utau) /
                (Hdd * Htt - Hdt * Hdt))
      =
      (Htt * uD * uD - 2 * Hdt * uD * utau + Hdd * utau * utau) /
      (Hdd * Htt - Hdt * Hdt) )
    /\
    ( Xhatw * (Xnextw - Xw) - Xhatw * Driftw - Xhatw * zetaw
      + Xhatpi * (Xnextpi - Xpi) - Xhatpi * Driftpi - Xhatpi * zetapi
      + Xhatmu * (Xnextmu - Xmu) - Xhatmu * Driftmu - Xhatmu * zetamu
      =
      Xhatw * (Xnextw - (Xw + Driftw + zetaw))
      + Xhatpi * (Xnextpi - (Xpi + Driftpi + zetapi))
      + Xhatmu * (Xnextmu - (Xmu + Driftmu + zetamu)) ).
Proof.
  intros Hdd Hdt Htt uD utau Xw Xpi Xmu Xnextw Xnextpi Xnextmu
         Driftw Driftpi Driftmu zetaw zetapi zetamu
         Xhatw Xhatpi Xhatmu Hdet.
  split.
  - assert (HD : Hdd * Htt - Hdt * Hdt <> 0) by exact Hdet.
    field; try exact HD; try ring; try lra.
  - ring.
Qed.
