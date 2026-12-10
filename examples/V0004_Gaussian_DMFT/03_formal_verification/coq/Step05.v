From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0004_step05_grouped_order_parameters :
  forall
    (HDD HDt Htt UwD UpD Qww Qwp Qpp Aw Ap Jw Jp
     qww qwp qpp qwe qpe qee kc ka epsf Gw Gpi Geta Fw Fpi Feta : R),
    Jw = UwD + Qww * Aw + Qwp * Ap ->
    Jp = UpD + Qwp * Aw + Qpp * Ap ->
    Fw = kc * Gw ->
    Fpi = ka * Gpi ->
    Feta = epsf * Geta ->
    ( (- (1 / 2)) *
        (HDD * (Jw * Jw) + 2 * HDt * (Jw * Jp) + Htt * (Jp * Jp))
      =
      (- (1 / 2)) *
        (HDD * ((UwD + Qww * Aw + Qwp * Ap) * (UwD + Qww * Aw + Qwp * Ap))
         + 2 * HDt * ((UwD + Qww * Aw + Qwp * Ap) * (UpD + Qwp * Aw + Qpp * Ap))
         + Htt * ((UpD + Qwp * Aw + Qpp * Ap) * (UpD + Qwp * Aw + Qpp * Ap))) )
    /\
    ( qww * (Fw * Fw)
      + 2 * qwp * Fw * Fpi
      + qpp * (Fpi * Fpi)
      + 2 * qwe * Fw * Feta
      + 2 * qpe * Fpi * Feta
      + qee * (Feta * Feta)
      =
      qww * (kc * kc) * (Gw * Gw)
      + 2 * qwp * (kc * ka * Gw * Gpi)
      + qpp * (ka * ka) * (Gpi * Gpi)
      + 2 * qwe * (kc * epsf * Gw * Geta)
      + 2 * qpe * (ka * epsf * Gpi * Geta)
      + qee * (epsf * epsf) * (Geta * Geta) ).
Proof.
  intros HDD HDt Htt UwD UpD Qww Qwp Qpp Aw Ap Jw Jp
         qww qwp qpp qwe qpe qee kc ka epsf Gw Gpi Geta Fw Fpi Feta
         HJw HJp HFw HFpi HFeta.
  split.
  - rewrite HJw, HJp.
    reflexivity.
  - rewrite HFw, HFpi, HFeta.
    ring.
Qed.
