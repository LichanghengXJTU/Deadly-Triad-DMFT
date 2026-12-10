From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0003_step08_dual_hst_and_langevin_grouping :
  forall (Hdd Hdt Htt uD utau : R)
         (xhw xhpi xhmu xw xpi xmu xwnext xpinext xmunext
          driftw driftpi driftmu zetaw zetapi zetamu : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) * uD
     + ((Hdd * utau - Hdt * uD) / (Hdd * Htt - Hdt ^ 2)) * utau
     = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
       / (Hdd * Htt - Hdt ^ 2))
    /\
    (xhw * (xwnext - xw) + xhpi * (xpinext - xpi) + xhmu * (xmunext - xmu)
     - xhw * driftw - xhpi * driftpi - xhmu * driftmu
     - xhw * zetaw - xhpi * zetapi - xhmu * zetamu
     =
     xhw * (xwnext - (xw + driftw + zetaw))
     + xhpi * (xpinext - (xpi + driftpi + zetapi))
     + xhmu * (xmunext - (xmu + driftmu + zetamu))).
Proof.
  intros Hdd Hdt Htt uD utau xhw xhpi xhmu xw xpi xmu xwnext xpinext xmunext
         driftw driftpi driftmu zetaw zetapi zetamu Hdet.
  repeat split.
  - unfold Rdiv. ring.
  - ring.
Qed.
