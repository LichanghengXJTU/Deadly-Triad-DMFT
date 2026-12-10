From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition quad2 (A B C D x y : R) : R :=
  A * x * x + B * x * y + C * y * x + D * y * y.

Definition S_compact
  (hH hQ HDD HDt Htt UwD Uwt UpD Upt UmuD Umut
   Qww Qwp Qwmu Qpp Qpmu Qmumu
   Jd Jt Jw Jp Jmu Fw Fp Fmu : R) : R :=
  hH * quad2 HDD HDt HDt Htt Jd Jt
  + (UwD * Jw * Jd + UpD * Jp * Jd + UmuD * Jmu * Jd
     + Uwt * Jw * Jt + Upt * Jp * Jt + Umut * Jmu * Jt)
  + hQ * (Qww * Fw * Fw + Qwp * Fw * Fp + Qwmu * Fw * Fmu
          + Qwp * Fp * Fw + Qpp * Fp * Fp + Qpmu * Fp * Fmu
          + Qwmu * Fmu * Fw + Qpmu * Fmu * Fp + Qmumu * Fmu * Fmu).

Definition S_grouped
  (hH hQ HDD HDt Htt UwD Uwt UpD Upt UmuD Umut
   Qww Qwp Qwmu Qpp Qpmu Qmumu
   Jd Jt Jw Jp Jmu Fw Fp Fmu : R) : R :=
  hH * (HDD * Jd * Jd + 2 * HDt * Jd * Jt + Htt * Jt * Jt)
  + (UwD * Jw * Jd + UpD * Jp * Jd + UmuD * Jmu * Jd
     + Uwt * Jw * Jt + Upt * Jp * Jt + Umut * Jmu * Jt)
  + hQ * (Qww * Fw * Fw + 2 * Qwp * Fw * Fp + Qpp * Fp * Fp
          + 2 * Qwmu * Fw * Fmu + 2 * Qpmu * Fp * Fmu
          + Qmumu * Fmu * Fmu).

Definition F_w (kc Gw : R) : R := kc * Gw.
Definition F_pi (ka Gp : R) : R := ka * Gp.
Definition F_mu (kmu Gmu : R) : R := kmu * Gmu.

Definition Qquad
  (hQ Qww Qwp Qpp Qwmu Qpmu Qmumu kc ka kmu Gw Gp Gmu : R) : R :=
  hQ * (Qww * (F_w kc Gw) * (F_w kc Gw)
        + 2 * Qwp * (F_w kc Gw) * (F_pi ka Gp)
        + Qpp * (F_pi ka Gp) * (F_pi ka Gp)
        + 2 * Qwmu * (F_w kc Gw) * (F_mu kmu Gmu)
        + 2 * Qpmu * (F_pi ka Gp) * (F_mu kmu Gmu)
        + Qmumu * (F_mu kmu Gmu) * (F_mu kmu Gmu)).

Definition Qscaled
  (hQ Qww Qwp Qpp Qwmu Qpmu Qmumu kc ka kmu Gw Gp Gmu : R) : R :=
  hQ * (Qww * (kc * kc) * (Gw * Gw)
        + 2 * Qwp * (kc * ka) * (Gw * Gp)
        + Qpp * (ka * ka) * (Gp * Gp)
        + 2 * Qwmu * (kc * kmu) * (Gw * Gmu)
        + 2 * Qpmu * (ka * kmu) * (Gp * Gmu)
        + Qmumu * (kmu * kmu) * (Gmu * Gmu)).

Theorem v0029_step05_grouped_order_parameters :
  forall hH hQ
    HDD HDt Htt UwD Uwt UpD Upt UmuD Umut
    Qww Qwp Qwmu Qpp Qpmu Qmumu
    Jd Jt Jw Jp Jmu Fw Fp Fmu
    Qwwbar Qwpbar Qppbar Qwmubar Qpmubar Qmumubar
    kc ka kmu Gw Gp Gmu : R,
    S_compact hH hQ HDD HDt Htt UwD Uwt UpD Upt UmuD Umut
      Qww Qwp Qwmu Qpp Qpmu Qmumu Jd Jt Jw Jp Jmu Fw Fp Fmu
    = S_grouped hH hQ HDD HDt Htt UwD Uwt UpD Upt UmuD Umut
      Qww Qwp Qwmu Qpp Qpmu Qmumu Jd Jt Jw Jp Jmu Fw Fp Fmu
    /\
    Qquad hQ Qwwbar Qwpbar Qppbar Qwmubar Qpmubar Qmumubar
      kc ka kmu Gw Gp Gmu
    = Qscaled hQ Qwwbar Qwpbar Qppbar Qwmubar Qpmubar Qmumubar
      kc ka kmu Gw Gp Gmu.
Proof.
  intros.
  split.
  - unfold S_compact, S_grouped, quad2.
    ring.
  - unfold Qquad, Qscaled, F_w, F_pi, F_mu.
    ring.
Qed.
