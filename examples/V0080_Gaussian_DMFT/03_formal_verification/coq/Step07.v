From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0080_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Sstates : nat) (inv_N : R) (Phi : Mat) (cc : Vec),
    inv_N = inv_sN * inv_sN ->
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r *
          (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
           + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
           + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
           + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
           + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
           + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) *
          (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
           + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
           + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
           + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
           + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
           + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
    (forall s : nat, (s < Sstates)%nat ->
       inv_sN * sumN N
         (fun j => Phi s j *
           (inv_sN * sumN Sstates (fun t => Phi t j * cc t)))
       = sumN Sstates
           (fun t => gram_from_Phi N inv_N Phi s t * cc t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Sstates inv_N Phi cc Hinv.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
       w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - intros s _Hs.
    unfold gram_from_Phi.
    rewrite Hinv.
    assert (Hrhs :
      sumN Sstates
        (fun t => ((inv_sN * inv_sN) *
          sumN N (fun j => Phi s j * Phi t j)) * cc t)
      = (inv_sN * inv_sN) *
          sumN N
            (fun j => sumN Sstates
              (fun t => Phi s j * (Phi t j * cc t)))).
    { transitivity
        (sumN Sstates
          (fun t => (inv_sN * inv_sN) *
            (sumN N (fun j => Phi s j * Phi t j) * cc t))).
      - apply sumN_ext; intros t _Ht; ring.
      - rewrite sumN_scale_l.
        f_equal.
        transitivity
          (sumN Sstates
            (fun t => sumN N
              (fun j => (Phi s j * Phi t j) * cc t))).
        + apply sumN_ext; intros t _Ht.
          symmetry.
          apply sumN_scale_r.
        + rewrite (sumN_comm Sstates N
            (fun t j => (Phi s j * Phi t j) * cc t)).
          apply sumN_ext; intros j _Hj.
          apply sumN_ext; intros t _Ht.
          ring.
    }
    assert (Hlhs :
      inv_sN * sumN N
        (fun j => Phi s j *
          (inv_sN * sumN Sstates (fun t => Phi t j * cc t)))
      = (inv_sN * inv_sN) *
          sumN N
            (fun j => sumN Sstates
              (fun t => Phi s j * (Phi t j * cc t)))).
    {
      assert (Hstep1 :
        sumN N
          (fun j => Phi s j *
            (inv_sN * sumN Sstates (fun t => Phi t j * cc t)))
        = inv_sN * sumN N
            (fun j => Phi s j * sumN Sstates
              (fun t => Phi t j * cc t))).
      { transitivity
          (sumN N
            (fun j => inv_sN *
              (Phi s j * sumN Sstates (fun t => Phi t j * cc t)))).
        - apply sumN_ext; intros j _Hj; ring.
        - apply sumN_scale_l.
      }
      rewrite Hstep1.
      assert (Hsum2 :
        sumN N
          (fun j => Phi s j * sumN Sstates
            (fun t => Phi t j * cc t))
        = sumN N
            (fun j => sumN Sstates
              (fun t => Phi s j * (Phi t j * cc t)))).
      { apply sumN_ext; intros j _Hj.
        symmetry.
        apply sumN_scale_l.
      }
      rewrite Hsum2.
      ring.
    }
    exact (eq_trans Hlhs (eq_sym Hrhs)).
Qed.
