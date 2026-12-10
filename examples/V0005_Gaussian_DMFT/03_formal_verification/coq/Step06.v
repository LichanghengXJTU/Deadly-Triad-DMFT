From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Theorem v0005_step06_macro_action_three_part_split :
  forall
    (Hdd Hdt Htt UwD Uwt UpD Upt UmD Umt Qww Qwp Qwm Qpp Qpm Qmm : R)
    (Hdd1 Hdt1 Htt1 UwD1 Uwt1 UpD1 Upt1 UmD1 Umt1
     Qww1 Qwp1 Qwm1 Qpp1 Qpm1 Qmm1 : R)
    (Hdd2 Hdt2 Htt2 UwD2 Uwt2 UpD2 Upt2 UmD2 Umt2
     Qww2 Qwp2 Qwm2 Qpp2 Qpm2 Qmm2 : R)
    (lHdd lHdt lHtt lUwD lUwt lUpD lUpt lUmD lUmt
     lQww lQwp lQwm lQpp lQpm lQmm : R)
    (C1 C2 : R),
  Hdd = Hdd1 + Hdd2 ->
  Hdt = Hdt1 + Hdt2 ->
  Htt = Htt1 + Htt2 ->
  UwD = UwD1 + UwD2 ->
  Uwt = Uwt1 + Uwt2 ->
  UpD = UpD1 + UpD2 ->
  Upt = Upt1 + Upt2 ->
  UmD = UmD1 + UmD2 ->
  Umt = Umt1 + Umt2 ->
  Qww = Qww1 + Qww2 ->
  Qwp = Qwp1 + Qwp2 ->
  Qwm = Qwm1 + Qwm2 ->
  Qpp = Qpp1 + Qpp2 ->
  Qpm = Qpm1 + Qpm2 ->
  Qmm = Qmm1 + Qmm2 ->
  ( - (lHdd * Hdd + 2 * lHdt * Hdt + lHtt * Htt +
       2 * (lUwD * UwD + lUwt * Uwt + lUpD * UpD + lUpt * Upt +
            lUmD * UmD + lUmt * Umt) +
       (lQww * Qww + 2 * lQwp * Qwp + 2 * lQwm * Qwm +
        lQpp * Qpp + 2 * lQpm * Qpm + lQmm * Qmm))
    + ( (lHdd * Hdd + 2 * lHdt * Hdt + lHtt * Htt +
         2 * (lUwD * UwD + lUwt * Uwt + lUpD * UpD + lUpt * Upt +
              lUmD * UmD + lUmt * Umt) +
         (lQww * Qww + 2 * lQwp * Qwp + 2 * lQwm * Qwm +
          lQpp * Qpp + 2 * lQpm * Qpm + lQmm * Qmm))
        + (lHdd * Hdd1 + 2 * lHdt * Hdt1 + lHtt * Htt1 +
           2 * (lUwD * UwD1 + lUwt * Uwt1 + lUpD * UpD1 + lUpt * Upt1 +
                lUmD * UmD1 + lUmt * Umt1) +
           (lQww * Qww1 + 2 * lQwp * Qwp1 + 2 * lQwm * Qwm1 +
            lQpp * Qpp1 + 2 * lQpm * Qpm1 + lQmm * Qmm1))
        + (lHdd * Hdd2 + 2 * lHdt * Hdt2 + lHtt * Htt2 +
           2 * (lUwD * UwD2 + lUwt * Uwt2 + lUpD * UpD2 + lUpt * Upt2 +
                lUmD * UmD2 + lUmt * Umt2) +
           (lQww * Qww2 + 2 * lQwp * Qwp2 + 2 * lQwm * Qwm2 +
            lQpp * Qpp2 + 2 * lQpm * Qpm2 + lQmm * Qmm2))
        + C1 + C2 )
    + ( (Hdd + 2 * Hdt + Htt +
         2 * (UwD + Uwt + UpD + Upt + UmD + Umt) +
         (Qww + 2 * Qwp + 2 * Qwm + Qpp + 2 * Qpm + Qmm))
        - (lHdd * Hdd1 + 2 * lHdt * Hdt1 + lHtt * Htt1 +
           2 * (lUwD * UwD1 + lUwt * Uwt1 + lUpD * UpD1 + lUpt * Upt1 +
                lUmD * UmD1 + lUmt * Umt1) +
           (lQww * Qww1 + 2 * lQwp * Qwp1 + 2 * lQwm * Qwm1 +
            lQpp * Qpp1 + 2 * lQpm * Qpm1 + lQmm * Qmm1))
        - (lHdd * Hdd2 + 2 * lHdt * Hdt2 + lHtt * Htt2 +
           2 * (lUwD * UwD2 + lUwt * Uwt2 + lUpD * UpD2 + lUpt * Upt2 +
                lUmD * UmD2 + lUmt * Umt2) +
           (lQww * Qww2 + 2 * lQwp * Qwp2 + 2 * lQwm * Qwm2 +
            lQpp * Qpp2 + 2 * lQpm * Qpm2 + lQmm * Qmm2))
        - C1 - C2 ) =
    (Hdd1 + 2 * Hdt1 + Htt1 +
     2 * (UwD1 + Uwt1 + UpD1 + Upt1 + UmD1 + Umt1) +
     (Qww1 + 2 * Qwp1 + 2 * Qwm1 + Qpp1 + 2 * Qpm1 + Qmm1))
    + (Hdd2 + 2 * Hdt2 + Htt2 +
       2 * (UwD2 + Uwt2 + UpD2 + Upt2 + UmD2 + Umt2) +
       (Qww2 + 2 * Qwp2 + 2 * Qwm2 + Qpp2 + 2 * Qpm2 + Qmm2)) ).
Proof.
  intros Hdd Hdt Htt UwD Uwt UpD Upt UmD Umt Qww Qwp Qwm Qpp Qpm Qmm
         Hdd1 Hdt1 Htt1 UwD1 Uwt1 UpD1 Upt1 UmD1 Umt1
         Qww1 Qwp1 Qwm1 Qpp1 Qpm1 Qmm1
         Hdd2 Hdt2 Htt2 UwD2 Uwt2 UpD2 Upt2 UmD2 Umt2
         Qww2 Qwp2 Qwm2 Qpp2 Qpm2 Qmm2
         lHdd lHdt lHtt lUwD lUwt lUpD lUpt lUmD lUmt
         lQww lQwp lQwm lQpp lQpm lQmm C1 C2
         H_Hdd H_Hdt H_Htt H_UwD H_Uwt H_UpD H_Upt H_UmD H_Umt
         H_Qww H_Qwp H_Qwm H_Qpp H_Qpm H_Qmm.
  subst Hdd.
  subst Hdt.
  subst Htt.
  subst UwD.
  subst Uwt.
  subst UpD.
  subst Upt.
  subst UmD.
  subst Umt.
  subst Qww.
  subst Qwp.
  subst Qwm.
  subst Qpp.
  subst Qpm.
  subst Qmm.
  ring.
Qed.
