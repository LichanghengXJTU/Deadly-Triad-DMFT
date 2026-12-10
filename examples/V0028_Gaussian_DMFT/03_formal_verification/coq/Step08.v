From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0028_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau zD ztau : R)
         (xw xpi xmu xnw xnpi xnm xhw xhpi xhmu
          dw dpi dmu zw zpi zmu : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ((Hdd * Htt - Hdt ^ 2) *
       (2 * (uD * zD + utau * ztau)
        - (Hdd * zD ^ 2 + 2 * Hdt * zD * ztau + Htt * ztau ^ 2))
     =
       (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
       - (Htt * (Hdd * zD + Hdt * ztau - uD) ^ 2
          - 2 * Hdt * (Hdd * zD + Hdt * ztau - uD)
                   * (Hdt * zD + Htt * ztau - utau)
          + Hdd * (Hdt * zD + Htt * ztau - utau) ^ 2))
    /\
    (xhw * (xnw - xw) + xhpi * (xnpi - xpi) + xhmu * (xnm - xmu)
       - xhw * dw - xhpi * dpi - xhmu * dmu
       - xhw * zw - xhpi * zpi - xhmu * zmu
     =
       xhw * (xnw - (xw + dw + zw))
       + xhpi * (xnpi - (xpi + dpi + zpi))
       + xhmu * (xnm - (xmu + dmu + zmu))).
Proof.
  intros.
  split; ring.
Qed.
