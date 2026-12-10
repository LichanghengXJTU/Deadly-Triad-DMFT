From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Definition v0026_det2 (Hdd Hdt Htt : R) : R :=
  Hdd * Htt - Hdt ^ 2.

Definition v0026_hst_Cdd (Hdd Hdt Htt : R) : R :=
  Htt / v0026_det2 Hdd Hdt Htt.

Definition v0026_hst_Cdt (Hdd Hdt Htt : R) : R :=
  (- Hdt) / v0026_det2 Hdd Hdt Htt.

Definition v0026_hst_Ctt (Hdd Hdt Htt : R) : R :=
  Hdd / v0026_det2 Hdd Hdt Htt.

Definition v0026_hst_quad_inv (Hdd Hdt Htt uD utau : R) : R :=
  uD * (v0026_hst_Cdd Hdd Hdt Htt * uD +
        v0026_hst_Cdt Hdd Hdt Htt * utau) +
  utau * (v0026_hst_Cdt Hdd Hdt Htt * uD +
          v0026_hst_Ctt Hdd Hdt Htt * utau).

Definition v0026_hst_quad_closed (Hdd Hdt Htt uD utau : R) : R :=
  (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
  v0026_det2 Hdd Hdt Htt.

Definition v0026_phase_residual (Xhat Xnext X Drift zeta : R) : R :=
  Xhat * (Xnext - X - Drift - zeta).

Definition v0026_phase_grouped (Xhat Xnext X Drift zeta : R) : R :=
  Xhat * (Xnext - (X + Drift + zeta)).

Theorem v0026_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau
          Xhw Xhpi Xhmu Xheta
          Xnw Xnpi Xnmu Xneta
          Xcw Xcpi Xcmu Xceta
          Dw Dpi Dmu Deta
          zw zpi zmu zeta : R),
    0 < Hdd * Htt - Hdt ^ 2 ->
    v0026_hst_quad_inv Hdd Hdt Htt uD utau =
      v0026_hst_quad_closed Hdd Hdt Htt uD utau /\
    v0026_hst_Cdd Hdd Hdt Htt * (Hdd * Htt - Hdt ^ 2) = Htt /\
    v0026_hst_Cdt Hdd Hdt Htt * (Hdd * Htt - Hdt ^ 2) = - Hdt /\
    v0026_hst_Ctt Hdd Hdt Htt * (Hdd * Htt - Hdt ^ 2) = Hdd /\
    (v0026_phase_residual Xhw Xnw Xcw Dw zw +
     v0026_phase_residual Xhpi Xnpi Xcpi Dpi zpi +
     v0026_phase_residual Xhmu Xnmu Xcmu Dmu zmu +
     v0026_phase_residual Xheta Xneta Xceta Deta zeta =
     v0026_phase_grouped Xhw Xnw Xcw Dw zw +
     v0026_phase_grouped Xhpi Xnpi Xcpi Dpi zpi +
     v0026_phase_grouped Xhmu Xnmu Xcmu Dmu zmu +
     v0026_phase_grouped Xheta Xneta Xceta Deta zeta).
Proof.
  intros Hdd Hdt Htt uD utau
         Xhw Xhpi Xhmu Xheta
         Xnw Xnpi Xnmu Xneta
         Xcw Xcpi Xcmu Xceta
         Dw Dpi Dmu Deta
         zw zpi zmu zeta Hdetpos.
  assert (Hdet : Hdd * Htt - Hdt ^ 2 <> 0) by lra.
  repeat split.
  - unfold v0026_hst_quad_inv, v0026_hst_quad_closed,
           v0026_hst_Cdd, v0026_hst_Cdt, v0026_hst_Ctt, v0026_det2.
    field; try exact Hdet; lra.
  - unfold v0026_hst_Cdd, v0026_det2.
    field; try exact Hdet; lra.
  - unfold v0026_hst_Cdt, v0026_det2.
    field; try exact Hdet; lra.
  - unfold v0026_hst_Ctt, v0026_det2.
    field; try exact Hdet; lra.
  - unfold v0026_phase_residual, v0026_phase_grouped.
    ring.
Qed.
