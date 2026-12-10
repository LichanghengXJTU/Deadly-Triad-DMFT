From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Check eq17_traj_2d_fourier_hst_completion_of_squares.
Check eq19_post_hst_linear_response_phase_grouping.

Definition v0001_step08_hst_quad_inv
  (Hdd Hdt Htt uD utau : R) : R :=
  (((Htt * uD + (- Hdt) * utau) * uD) +
   (((- Hdt) * uD + Hdd * utau) * utau)) /
  (Hdd * Htt - Hdt ^ 2).

Definition v0001_step08_hst_quad_expanded
  (Hdd Hdt Htt uD utau : R) : R :=
  (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
  (Hdd * Htt - Hdt ^ 2).

Definition v0001_step08_phase_lhs
  (Xhatw Xhatpi Xhatmu Xnextw Xnextpi Xnextmu
   Xw Xpi Xmu Driftw Driftpi Driftmu zetaw zetapi zetamu : R) : R :=
  Xhatw * (Xnextw - Xw) +
  Xhatpi * (Xnextpi - Xpi) +
  Xhatmu * (Xnextmu - Xmu) -
  Xhatw * Driftw -
  Xhatpi * Driftpi -
  Xhatmu * Driftmu -
  Xhatw * zetaw -
  Xhatpi * zetapi -
  Xhatmu * zetamu.

Definition v0001_step08_phase_rhs
  (Xhatw Xhatpi Xhatmu Xnextw Xnextpi Xnextmu
   Xw Xpi Xmu Driftw Driftpi Driftmu zetaw zetapi zetamu : R) : R :=
  Xhatw * (Xnextw - (Xw + Driftw + zetaw)) +
  Xhatpi * (Xnextpi - (Xpi + Driftpi + zetapi)) +
  Xhatmu * (Xnextmu - (Xmu + Driftmu + zetamu)).

Theorem v0001_step08_dual_hst_and_langevin_grouping :
  forall Hdd Hdt Htt uD utau
         Xhatw Xhatpi Xhatmu Xnextw Xnextpi Xnextmu
         Xw Xpi Xmu Driftw Driftpi Driftmu zetaw zetapi zetamu,
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (v0001_step08_hst_quad_inv Hdd Hdt Htt uD utau =
      v0001_step08_hst_quad_expanded Hdd Hdt Htt uD utau /\
     v0001_step08_phase_lhs Xhatw Xhatpi Xhatmu Xnextw Xnextpi Xnextmu
       Xw Xpi Xmu Driftw Driftpi Driftmu zetaw zetapi zetamu =
     v0001_step08_phase_rhs Xhatw Xhatpi Xhatmu Xnextw Xnextpi Xnextmu
       Xw Xpi Xmu Driftw Driftpi Driftmu zetaw zetapi zetamu).
Proof.
  intros Hdd Hdt Htt uD utau
         Xhatw Xhatpi Xhatmu Xnextw Xnextpi Xnextmu
         Xw Xpi Xmu Driftw Driftpi Driftmu zetaw zetapi zetamu Hdet.
  split.
  - unfold v0001_step08_hst_quad_inv, v0001_step08_hst_quad_expanded.
    assert (Hnum :
      (Htt * uD + (- Hdt) * utau) * uD +
      ((- Hdt) * uD + Hdd * utau) * utau =
      Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) by ring.
    rewrite Hnum.
    reflexivity.
  - unfold v0001_step08_phase_lhs, v0001_step08_phase_rhs.
    ring.
Qed.
