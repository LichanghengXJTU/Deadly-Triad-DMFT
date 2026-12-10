From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction.
From V0001DMFT Require Import Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step05_F (m G : R) : R := m * G.
Definition step05_H (K C : R) : R := K * C.
Definition step05_U (K G : R) : R := K * G.
Definition step05_Q (G C : R) : R := G * C.

Theorem v0001_step05_grouped_order_parameters :
  forall
    (mW mPi mMu Gw Gpi Gmu : R)
    (QwwBare QwpiBare QpiwBare QpipiBare QmumuBare
     QwmuBare QmuwBare QpimuBare QmupiBare : R)
    (Kdd Kdt Ktt Cdd Cdt Ctt : R)
    (Kwd Kwt Kpd Kpt : R)
    (Gwd Gwt Gpd Gpt : R)
    (Gww Gwp Gpp Cww Cwp Cpp : R)
    (Jd Jt : R),
  ( QwwBare * (step05_F mW Gw)^2
    + QwpiBare * (step05_F mW Gw) * (step05_F mPi Gpi)
    + QpiwBare * (step05_F mPi Gpi) * (step05_F mW Gw)
    + QpipiBare * (step05_F mPi Gpi)^2
    + QmumuBare * (step05_F mMu Gmu)^2
    + QwmuBare * (step05_F mW Gw) * (step05_F mMu Gmu)
    + QmuwBare * (step05_F mMu Gmu) * (step05_F mW Gw)
    + QpimuBare * (step05_F mPi Gpi) * (step05_F mMu Gmu)
    + QmupiBare * (step05_F mMu Gmu) * (step05_F mPi Gpi)
    =
    QwwBare * mW^2 * Gw^2
    + (QwpiBare + QpiwBare) * mW * mPi * Gw * Gpi
    + QpipiBare * mPi^2 * Gpi^2
    + QmumuBare * mMu^2 * Gmu^2
    + (QwmuBare + QmuwBare) * mW * mMu * Gw * Gmu
    + (QpimuBare + QmupiBare) * mPi * mMu * Gpi * Gmu )
  /\
  ( - (1/2) * ( (step05_H Kdd Cdd) * Jd^2
               + (step05_H Kdt Cdt) * Jd * Jt
               + (step05_H Kdt Cdt) * Jt * Jd
               + (step05_H Ktt Ctt) * Jt^2 )
    - ( (step05_U Kwd Gwd) * Jd + (step05_U Kwt Gwt) * Jt ) * (step05_F mW Gw)
    - ( (step05_U Kpd Gpd) * Jd + (step05_U Kpt Gpt) * Jt ) * (step05_F mPi Gpi)
    - (1/2) * ( (step05_Q Gww Cww) * (step05_F mW Gw)^2
               + (step05_Q Gwp Cwp) * (step05_F mW Gw) * (step05_F mPi Gpi)
               + (step05_Q Gwp Cwp) * (step05_F mPi Gpi) * (step05_F mW Gw)
               + (step05_Q Gpp Cpp) * (step05_F mPi Gpi)^2 ) )
  =
  ( - (1/2) * ( (step05_H Kdd Cdd) * Jd^2
               + 2 * (step05_H Kdt Cdt) * Jd * Jt
               + (step05_H Ktt Ctt) * Jt^2 )
    - ( (step05_U Kwd Gwd) * Jd + (step05_U Kwt Gwt) * Jt ) * (step05_F mW Gw)
    - ( (step05_U Kpd Gpd) * Jd + (step05_U Kpt Gpt) * Jt ) * (step05_F mPi Gpi)
    - (1/2) * ( (step05_Q Gww Cww) * (step05_F mW Gw)^2
               + 2 * (step05_Q Gwp Cwp) * (step05_F mW Gw) * (step05_F mPi Gpi)
               + (step05_Q Gpp Cpp) * (step05_F mPi Gpi)^2 ) ).
Proof.
  intros.
  repeat split.
  - unfold step05_F.
    ring.
  - unfold step05_F.
    unfold step05_H.
    unfold step05_U.
    unfold step05_Q.
    field; lra.
Qed.
