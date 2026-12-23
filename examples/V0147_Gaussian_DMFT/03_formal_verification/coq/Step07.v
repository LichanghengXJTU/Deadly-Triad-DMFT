From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0147_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu
     cw_sc cpi_sc cmu_sc yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (c4_w c4_pi c4_mu c4_eta : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_traj_single_exponent cw_sc cpi_sc cmu_sc yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
             + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
             + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
             + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
             + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
             + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
       - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
                  + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                  + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
                  + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                  + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
                  + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
    (forall (S : nat) (inv_sN4 : R) (Phi : Mat) (s : nat),
       inv_sN4 * sumN N
         (fun j => (inv_sN4 * sumN S (fun t => Phi t j * c4_w t)) * Phi s j)
         = sumN S (fun t => gram_from_Phi N (inv_sN4 * inv_sN4) Phi s t * c4_w t) /\
       inv_sN4 * sumN N
         (fun j => (inv_sN4 * sumN S (fun t => Phi t j * c4_pi t)) * Phi s j)
         = sumN S (fun t => gram_from_Phi N (inv_sN4 * inv_sN4) Phi s t * c4_pi t) /\
       inv_sN4 * sumN N
         (fun j => (inv_sN4 * sumN S (fun t => Phi t j * c4_mu t)) * Phi s j)
         = sumN S (fun t => gram_from_Phi N (inv_sN4 * inv_sN4) Phi s t * c4_mu t) /\
       inv_sN4 * sumN N
         (fun j => (inv_sN4 * sumN S (fun t => Phi t j * c4_eta t)) * Phi s j)
         = sumN S (fun t => gram_from_Phi N (inv_sN4 * inv_sN4) Phi s t * c4_eta t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu
         cw_sc cpi_sc cmu_sc yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         c4_w c4_pi c4_mu c4_eta.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu
      cw_sc cpi_sc cmu_sc yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  assert (Hker :
    forall (S : nat) (invS : R) (Phi : Mat) (c : nat -> R) (s : nat),
      invS * sumN N
        (fun j => (invS * sumN S (fun t => Phi t j * c t)) * Phi s j)
      = sumN S
        (fun t => gram_from_Phi N (invS * invS) Phi s t * c t)).
  {
    intros S invS Phi c s.
    unfold gram_from_Phi.
    assert (H1 :
      sumN N (fun j => (invS * sumN S (fun t => Phi t j * c t)) * Phi s j)
      = invS * sumN N (fun j => (sumN S (fun t => Phi t j * c t)) * Phi s j)).
    {
      transitivity
        (sumN N (fun j => invS * ((sumN S (fun t => Phi t j * c t)) * Phi s j))).
      - apply sumN_ext; intros j Hj; ring.
      - apply sumN_scale_l.
    }
    rewrite H1.
    assert (H2 :
      sumN N (fun j => (sumN S (fun t => Phi t j * c t)) * Phi s j)
      = sumN S (fun t => sumN N (fun j => (Phi t j * c t) * Phi s j))).
    {
      transitivity
        (sumN N (fun j => sumN S (fun t => (Phi t j * c t) * Phi s j))).
      - apply sumN_ext; intros j Hj; symmetry; apply sumN_scale_r.
      - apply sumN_comm.
    }
    rewrite H2.
    assert (H3 :
      sumN S (fun t => sumN N (fun j => (Phi t j * c t) * Phi s j))
      = sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    {
      apply sumN_ext; intros t Ht.
      transitivity (sumN N (fun j => (Phi s j * Phi t j) * c t)).
      - apply sumN_ext; intros j Hj; ring.
      - apply sumN_scale_r.
    }
    rewrite H3.
    assert (H4 :
      sumN S (fun t => ((invS * invS) * sumN N (fun j => Phi s j * Phi t j)) * c t)
      = (invS * invS) * sumN S (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)).
    {
      transitivity
        (sumN S (fun t => (invS * invS) * (sumN N (fun j => Phi s j * Phi t j) * c t))).
      - apply sumN_ext; intros t Ht; ring.
      - apply sumN_scale_l.
    }
    rewrite H4.
    ring.
  }
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - intros S inv_sN4 Phi s.
    repeat match goal with
    | |- _ /\ _ => split
    end.
    + exact (Hker S inv_sN4 Phi c4_w s).
    + exact (Hker S inv_sN4 Phi c4_pi s).
    + exact (Hker S inv_sN4 Phi c4_mu s).
    + exact (Hker S inv_sN4 Phi c4_eta s).
Qed.
