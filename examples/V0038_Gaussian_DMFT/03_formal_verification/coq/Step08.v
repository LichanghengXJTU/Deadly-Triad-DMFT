From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0038_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (xhw xhpi xhmu xheta
          xnextw xnextpi xnextmu xnexteta
          xnw xnpi xnmu xneta
          driftw driftpi driftmu drifteta
          zetaw zetapi zetamu zetaeta : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
     + utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
     = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
       / (Hdd * Htt - Hdt ^ 2))
    /\
    (xhw * (xnextw - xnw)
     + xhpi * (xnextpi - xnpi)
     + xhmu * (xnextmu - xnmu)
     + xheta * (xnexteta - xneta)
     - (xhw * driftw + xhpi * driftpi + xhmu * driftmu + xheta * drifteta)
     - (xhw * zetaw + xhpi * zetapi + xhmu * zetamu + xheta * zetaeta)
     =
     xhw * (xnextw - (xnw + driftw + zetaw))
     + xhpi * (xnextpi - (xnpi + driftpi + zetapi))
     + xhmu * (xnextmu - (xnmu + driftmu + zetamu))
     + xheta * (xnexteta - (xneta + drifteta + zetaeta))).
Proof.
  intros Hdd Hdt Htt uD utau
         xhw xhpi xhmu xheta
         xnextw xnextpi xnextmu xnexteta
         xnw xnpi xnmu xneta
         driftw driftpi driftmu drifteta
         zetaw zetapi zetamu zetaeta Hdet.
  split.
  - unfold Rdiv. ring.
  - ring.
Qed.
