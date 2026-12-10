From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0005_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (xw xpi xmu xnw xnpi xnmu : R)
         (xhw xhpi xhmu : R)
         (dw dpi dmu : R)
         (zw zpi zmu : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    and
      (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
       + utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
       =
       (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
         / (Hdd * Htt - Hdt ^ 2))
      (xhw * (xnw - xw) - xhw * dw - xhw * zw
       + xhpi * (xnpi - xpi) - xhpi * dpi - xhpi * zpi
       + xhmu * (xnmu - xmu) - xhmu * dmu - xhmu * zmu
       =
       xhw * (xnw - (xw + dw + zw))
       + xhpi * (xnpi - (xpi + dpi + zpi))
       + xhmu * (xnmu - (xmu + dmu + zmu))).
Proof.
  intros Hdd Hdt Htt uD utau xw xpi xmu xnw xnpi xnmu xhw xhpi xhmu dw dpi dmu zw zpi zmu Hdet.
  split.
  - field; try assumption; lra.
  - ring.
Qed.
