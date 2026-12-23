From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0145_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (inv_N : R),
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
    /\ (inv_sN * inv_sN = inv_N ->
          forall s : nat,
            inv_sN * sumN N (fun j => Phi s j *
                (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
            = sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * c t))
    /\ (forall s t : nat,
          gram_from_Phi N inv_N Phi s t = gram_from_Phi N inv_N Phi t s).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi c inv_N.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq.
  cbv zeta in Heq.
  destruct Heq as [Htraj [Hpair HSAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact HSAC.
  - intros Hinv s.
    unfold gram_from_Phi.
    assert (Hstep1 :
      sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
      = inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
    { rewrite <- (sumN_scale_l N inv_sN
          (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
      apply sumN_ext. intros j Hj. ring. }
    rewrite Hstep1.
    replace (inv_sN * (inv_sN * sumN N
                (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))))
      with (inv_N * sumN N
                (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)))
      by (rewrite <- Hinv; ring).
    assert (HrewriteN :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
      = sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
    { apply sumN_ext. intros j Hj.
      rewrite <- (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c t)).
      reflexivity. }
    rewrite HrewriteN.
    rewrite (sumN_comm N Sdim (fun j t => Phi s j * (Phi t j * c t))).
    assert (Hinner2 :
      sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))
      = sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)).
    { apply sumN_ext. intros t Ht.
      rewrite <- (sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)).
      apply sumN_ext. intros j Hj. ring. }
    rewrite Hinner2.
    rewrite <- (sumN_scale_l Sdim inv_N
      (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)).
    apply sumN_ext. intros t Ht. ring.
  - intros s t.
    unfold gram_from_Phi.
    assert (Hs :
      sumN N (fun j => Phi s j * Phi t j)
      = sumN N (fun j => Phi t j * Phi s j)).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hs.
    reflexivity.
Qed.
