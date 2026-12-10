From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST.
Open Scope R_scope.

Theorem v0010_step07_causal_saddle_reduction :
  forall
    (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (phi11 phi12 phi21 phi22 cw1 cw2 : R),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    ((1 / sqrt 2) * (phi11 * ((1 / sqrt 2) * (phi11 * cw1 + phi21 * cw2))
                    + phi12 * ((1 / sqrt 2) * (phi12 * cw1 + phi22 * cw2)))
     =
     (1 / 2) * ((phi11 * phi11 + phi12 * phi12) * cw1
              + (phi11 * phi21 + phi12 * phi22) * cw2)) /\
    ((1 / sqrt 2) * (phi21 * ((1 / sqrt 2) * (phi11 * cw1 + phi21 * cw2))
                    + phi22 * ((1 / sqrt 2) * (phi12 * cw1 + phi22 * cw2)))
     =
     (1 / 2) * ((phi21 * phi11 + phi22 * phi12) * cw1
              + (phi21 * phi21 + phi22 * phi22) * cw2)).
Proof.
  intros.
  assert (Hsq : sqrt 2 * sqrt 2 = 2).
  { apply sqrt_sqrt. lra. }
  assert (Hnz : sqrt 2 <> 0).
  { apply Rgt_not_eq. apply sqrt_lt_R0. lra. }
  assert (Hc2 : (1 / sqrt 2) * (1 / sqrt 2) = 1 / 2).
  { assert (Hden : 1 / (sqrt 2 * sqrt 2) = 1 / 2).
    { rewrite Hsq. reflexivity. }
    assert (Hinv : / (sqrt 2 * sqrt 2) = / (sqrt 2) * / (sqrt 2)).
    { apply Rinv_mult_distr; exact Hnz. }
    rewrite <- Hden.
    unfold Rdiv.
    rewrite Hinv.
    ring. }
  repeat split.
  - exact (proj1 (proj2
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB
        B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt
        w_R X Xhat))).
  - rewrite <- Hc2. ring.
  - rewrite <- Hc2. ring.
Qed.
