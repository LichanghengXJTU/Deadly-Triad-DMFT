From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Definition v0016_step08_det (Hdd Hdt Htt : R) : R :=
  Hdd * Htt - Hdt ^ 2.

Definition v0016_step08_qform (Hdd Hdt Htt uD utau : R) : R :=
  Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2.

Definition v0016_step08_qinv (Hdd Hdt Htt uD utau : R) : R :=
  (Htt * uD - Hdt * utau) * uD +
  (- Hdt * uD + Hdd * utau) * utau.

Theorem v0016_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (Xw Xpi Xmu Xeta Xnextw Xnextpi Xnextmu Xnexteta
          Xhatw Xhatpi Xhatmu Xhateta
          Driftw Driftpi Driftmu Drifteta
          zetaw zetapi zetamu zetaeta : R),
    v0016_step08_det Hdd Hdt Htt <> 0 ->
    and
      (v0016_step08_qform Hdd Hdt Htt uD utau /
       v0016_step08_det Hdd Hdt Htt =
       v0016_step08_qinv Hdd Hdt Htt uD utau /
       v0016_step08_det Hdd Hdt Htt)
      ((Xhatw * (Xnextw - Xw) + Xhatpi * (Xnextpi - Xpi) +
        Xhatmu * (Xnextmu - Xmu) + Xhateta * (Xnexteta - Xeta))
       - (Xhatw * Driftw + Xhatpi * Driftpi +
          Xhatmu * Driftmu + Xhateta * Drifteta)
       - (Xhatw * zetaw + Xhatpi * zetapi +
          Xhatmu * zetamu + Xhateta * zetaeta)
       =
       Xhatw * (Xnextw - (Xw + Driftw + zetaw)) +
       Xhatpi * (Xnextpi - (Xpi + Driftpi + zetapi)) +
       Xhatmu * (Xnextmu - (Xmu + Driftmu + zetamu)) +
       Xhateta * (Xnexteta - (Xeta + Drifteta + zetaeta))).
Proof.
  intros Hdd Hdt Htt uD utau
         Xw Xpi Xmu Xeta Xnextw Xnextpi Xnextmu Xnexteta
         Xhatw Xhatpi Xhatmu Xhateta
         Driftw Driftpi Driftmu Drifteta
         zetaw zetapi zetamu zetaeta Hdet.
  split.
  - unfold v0016_step08_qform.
    unfold v0016_step08_qinv.
    assert (Hnum :
      Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2 =
      (Htt * uD - Hdt * utau) * uD +
      (- Hdt * uD + Hdd * utau) * utau) by ring.
    rewrite Hnum.
    reflexivity.
  - ring.
Qed.
