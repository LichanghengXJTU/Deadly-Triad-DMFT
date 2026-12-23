From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0203_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Sdim : nat) (Phi : Mat) (c : Vec),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
    /\ S_collective_pair B_r
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
       = - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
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
                    + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))
    /\ (forall s : nat,
          (s < Sdim)%nat ->
          sumN Sdim (fun t : nat => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t)
          = inv_sN * sumN N (fun j : nat =>
              Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))).
Proof.
  intros.
  destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
              N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
              Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
              LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as [Htraj [Hpair Hac]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact Hac.
  - intros s Hs.
    unfold gram_from_Phi.
    assert (Hleft :
      sumN Sdim (fun t : nat => ((inv_sN * inv_sN) * sumN N (fun j : nat => Phi s j * Phi t j)) * c t)
      = (inv_sN * inv_sN) * sumN Sdim (fun t : nat => (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
    {
      transitivity (sumN Sdim (fun t : nat => (inv_sN * inv_sN) * ((sumN N (fun j : nat => Phi s j * Phi t j)) * c t))).
      - apply sumN_ext; intros t Ht; ring.
      - rewrite (sumN_scale_l Sdim (inv_sN * inv_sN) (fun t : nat => (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
        reflexivity.
    }
    assert (Hinner_sum :
      sumN N (fun j : nat => Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
      = inv_sN * sumN N (fun j : nat => sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t)))).
    {
      transitivity (sumN N (fun j : nat => inv_sN * (sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t))))).
      - apply sumN_ext; intros j Hj.
        replace (Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
          with (inv_sN * (Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))) by ring.
        rewrite <- (sumN_scale_l Sdim (Phi s j) (fun t : nat => Phi t j * c t)).
        ring.
      - rewrite (sumN_scale_l N inv_sN (fun j : nat => sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t)))).
        reflexivity.
    }
    assert (Hcomm :
      sumN N (fun j : nat => sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t)))
      = sumN Sdim (fun t : nat => (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
    {
      transitivity (sumN Sdim (fun t : nat => sumN N (fun j : nat => Phi s j * (Phi t j * c t)))).
      - apply sumN_comm.
      - apply sumN_ext; intros t Ht.
        transitivity (sumN N (fun j : nat => (Phi s j * Phi t j) * c t)).
        + apply sumN_ext; intros j Hj; ring.
        + apply sumN_scale_r.
    }
    assert (Hright :
      inv_sN * sumN N (fun j : nat => Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
      = (inv_sN * inv_sN) * sumN Sdim (fun t : nat => (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
    {
      transitivity ((inv_sN * inv_sN) * sumN N (fun j : nat => sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t)))).
      - rewrite Hinner_sum. ring.
      - rewrite Hcomm. reflexivity.
    }
    rewrite Hleft.
    rewrite Hright.
    reflexivity.
Qed.
