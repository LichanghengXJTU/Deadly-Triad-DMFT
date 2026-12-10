From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0007_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (s p11 p12 p21 p22 c1 c2 : R),
    s = sqrt 2 ->
    (1 / s) * (1 / s) = (1 / 2) ->
    (S_collective_pair B_r
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) /\ 
    ((1 / s) * (p11 * ((1 / s) * (p11 * c1 + p21 * c2)) +
               p12 * ((1 / s) * (p12 * c1 + p22 * c2))) =
      (1 / 2) * ((p11 * p11 + p12 * p12) * c1 +
                 (p11 * p21 + p12 * p22) * c2)) /\ 
    ((1 / s) * (p21 * ((1 / s) * (p11 * c1 + p21 * c2)) +
               p22 * ((1 / s) * (p12 * c1 + p22 * c2))) =
      (1 / 2) * ((p21 * p11 + p22 * p12) * c1 +
                 (p21 * p21 + p22 * p22) * c2)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         s p11 p12 p21 p22 c1 c2 Hs_sqrt Hsq_inv.
  destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat)
    as [Htraj [Hpair HAC]].
  repeat split.
  - exact Hpair.
  - rewrite <- Hsq_inv.
    ring.
  - rewrite <- Hsq_inv.
    ring.
Qed.
