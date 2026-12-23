From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0138_step07_causal_saddle_reduction :
  forall (N M ns : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (coef : Vec) (s : nat) (invk : R),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    S_collective_pair B_r OP0 L0 = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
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
    invk * sumN N (fun j => Phi s j * (invk * sumN ns (fun i => Phi i j * coef i)))
      = dot ns (fun i => gram_from_Phi N (invk * invk) Phi s i) coef.
Proof.
  intros N M ns KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi coef s invk.
  cbv zeta.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hcoll HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hcoll.
  - exact Htraj.
  - exact HAC.
  - unfold dot, gram_from_Phi.
    assert (HL :
      invk * sumN N (fun j => Phi s j * (invk * sumN ns (fun i => Phi i j * coef i)))
      = sumN N (fun j => sumN ns (fun i => (invk * invk) * (Phi s j * (Phi i j * coef i))))).
    {
      rewrite <- (sumN_scale_l N invk
        (fun j => Phi s j * (invk * sumN ns (fun i => Phi i j * coef i)))).
      apply sumN_ext.
      intros j Hj.
      rewrite (sumN_scale_l ns (invk * invk)
        (fun i => Phi s j * (Phi i j * coef i))).
      rewrite (sumN_scale_l ns (Phi s j)
        (fun i => Phi i j * coef i)).
      ring.
    }
    rewrite HL.
    rewrite sumN_comm.
    apply sumN_ext.
    intros i Hi.
    rewrite (sumN_scale_l N (invk * invk)
      (fun j => Phi s j * (Phi i j * coef i))).
    replace (sumN N (fun j => Phi s j * (Phi i j * coef i)))
      with (sumN N (fun j => (Phi s j * Phi i j) * coef i))
      by (apply sumN_ext; intros j _; ring).
    rewrite (sumN_scale_r N (coef i) (fun j => Phi s j * Phi i j)).
    ring.
Qed.
