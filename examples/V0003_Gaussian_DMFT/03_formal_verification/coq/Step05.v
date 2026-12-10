From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0003_step05_grouped_order_parameters :
  forall (cw cpi fstar cpia Dfield Tfield Pw Pp
          HDD HDt Htt Qww Qpp Qwp
          UwD UwT UpD UpT
          kc ka Gw Gpi Qnww Qnwp Qnpp : R),
    cpia = cpi * fstar ->
    HDD = Dfield * Dfield ->
    HDt = Dfield * Tfield ->
    Htt = Tfield * Tfield ->
    Qww = Pw * Pw ->
    Qpp = Pp * Pp ->
    Qwp = Pw * Pp ->
    UwD = Pw * Dfield ->
    UwT = Pw * Tfield ->
    UpD = Pp * Dfield ->
    UpT = Pp * Tfield ->
    Qnww = Gw * Gw ->
    Qnwp = Gw * Gpi ->
    Qnpp = Gpi * Gpi ->
    (( - (1 / 2)) * (cw * Pw + Dfield + Tfield) * (cw * Pw + Dfield + Tfield)
     + ( - (1 / 2)) * (cpia * Pp + 2 * Dfield - Tfield) * (cpia * Pp + 2 * Dfield - Tfield)
     - cw * cpia * Pw * Pp
     =
     ( - (1 / 2)) * (cw * cw * Qww + cpia * cpia * Qpp
       + 2 * cw * cpia * Qwp + 5 * HDD - 2 * HDt + 2 * Htt
       + 2 * cw * (UwD + UwT)
       + 2 * cpia * (2 * UpD - UpT))) /\    (( - (1 / 2)) * (kc * Gw + ka * Gpi) * (kc * Gw + ka * Gpi)
     =
     ( - (1 / 2)) * (kc * kc * Qnww + 2 * kc * ka * Qnwp + ka * ka * Qnpp)).
Proof.
  intros cw cpi fstar cpia Dfield Tfield Pw Pp
         HDD HDt Htt Qww Qpp Qwp
         UwD UwT UpD UpT
         kc ka Gw Gpi Qnww Qnwp Qnpp
         Hcpia HHDD HHDt HHtt HQww HQpp HQwp
         HUwD HUwT HUpD HUpT HQnww HQnwp HQnpp.
  subst.
  split.
  - field; lra.
  - field; lra.
Qed.
