From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0021_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    forall (XnW XnP XnM XnE XnWnext XnPnext XnMnext XnEnext
            XhW XhP XhM XhE DriftW DriftP DriftM DriftE
            zetaW zetaP zetaM zetaE : R),
      (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
       + utau * ((Hdd * utau - Hdt * uD) / (Hdd * Htt - Hdt ^ 2))
       = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
         / (Hdd * Htt - Hdt ^ 2))
      /\
      (XhW * (XnWnext - XnW) + XhP * (XnPnext - XnP)
       + XhM * (XnMnext - XnM) + XhE * (XnEnext - XnE)
       - (XhW * DriftW + XhP * DriftP + XhM * DriftM + XhE * DriftE)
       - (XhW * zetaW + XhP * zetaP + XhM * zetaM + XhE * zetaE)
       = XhW * (XnWnext - (XnW + DriftW + zetaW))
         + XhP * (XnPnext - (XnP + DriftP + zetaP))
         + XhM * (XnMnext - (XnM + DriftM + zetaM))
         + XhE * (XnEnext - (XnE + DriftE + zetaE))).
Proof.
  intros Hdd Hdt Htt uD utau Hdet.
  intros XnW XnP XnM XnE XnWnext XnPnext XnMnext XnEnext
         XhW XhP XhM XhE DriftW DriftP DriftM DriftE
         zetaW zetaP zetaM zetaE.
  split.
  - field; try assumption; ring.
  - ring.
Qed.
