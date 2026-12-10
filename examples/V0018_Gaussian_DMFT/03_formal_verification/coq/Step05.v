From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0018_step05_grouped_order_parameters :
  forall
    (HDD HDt HDS Htt HtS HSS : R)
    (UwD UpiD UmuD Uwt Upit Umut UwS UpiS UmuS : R)
    (Qww Qwpi Qwmu Qpipi Qpimu Qmumu : R)
    (J1 J2 J3 Fw Fpi Fmu : R)
    (kc ka kmu Qwwq Qwpiq Qwmuq Qpipiq Qpimuq Qmumuq : R)
    (Gwq Gpiq Gmuq : R),
    ( ((- (Rinv 2)) *
        (HDD * J1 ^ 2
         + Htt * J2 ^ 2
         + HSS * J3 ^ 2
         + 2 * HDt * J1 * J2
         + 2 * HDS * J1 * J3
         + 2 * HtS * J2 * J3
         + 2 * Fw * (UwD * J1 + Uwt * J2 + UwS * J3)
         + 2 * Fpi * (UpiD * J1 + Upit * J2 + UpiS * J3)
         + 2 * Fmu * (UmuD * J1 + Umut * J2 + UmuS * J3)
         + Qww * Fw ^ 2
         + Qpipi * Fpi ^ 2
         + Qmumu * Fmu ^ 2
         + 2 * Qwpi * Fw * Fpi
         + 2 * Qwmu * Fw * Fmu
         + 2 * Qpimu * Fpi * Fmu))
      =
      ((- (Rinv 2)) *
        (HDD * J1 ^ 2
         + Htt * J2 ^ 2
         + HSS * J3 ^ 2
         + 2 * HDt * J1 * J2
         + 2 * HDS * J1 * J3
         + 2 * HtS * J2 * J3
         + 2 * (J1 * (UwD * Fw + UpiD * Fpi + UmuD * Fmu)
                + J2 * (Uwt * Fw + Upit * Fpi + Umut * Fmu)
                + J3 * (UwS * Fw + UpiS * Fpi + UmuS * Fmu))
         + Qww * Fw ^ 2
         + Qpipi * Fpi ^ 2
         + Qmumu * Fmu ^ 2
         + 2 * Qwpi * Fw * Fpi
         + 2 * Qwmu * Fw * Fmu
         + 2 * Qpimu * Fpi * Fmu)) )
    /\
    ( (Rinv 2 * Qwwq * (kc * Gwq) ^ 2
       + Qwpiq * (kc * Gwq) * (ka * Gpiq)
       + Qwmuq * (kc * Gwq) * (kmu * Gmuq)
       + Rinv 2 * Qpipiq * (ka * Gpiq) ^ 2
       + Qpimuq * (ka * Gpiq) * (kmu * Gmuq)
       + Rinv 2 * Qmumuq * (kmu * Gmuq) ^ 2)
      =
      (Rinv 2 * kc ^ 2 * Qwwq * Gwq ^ 2
       + kc * ka * Qwpiq * Gwq * Gpiq
       + kc * kmu * Qwmuq * Gwq * Gmuq
       + Rinv 2 * ka ^ 2 * Qpipiq * Gpiq ^ 2
       + ka * kmu * Qpimuq * Gpiq * Gmuq
       + Rinv 2 * kmu ^ 2 * Qmumuq * Gmuq ^ 2) ).
Proof.
  intros.
  split; ring.
Qed.
