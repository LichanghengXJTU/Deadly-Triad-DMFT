From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_span_projection :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c_w : Vec) (s : nat),
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_w t)))
    = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t).
Proof.
  intros N Sdim inv_sN Phi c_w s.
  unfold gram_from_Phi.
  assert (Hstep1 :
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_w t)))
    = inv_sN * inv_sN * sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c_w t)))).
  {
    assert (Hext :
      sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_w t)))
      = sumN N (fun j => inv_sN * sumN Sdim (fun t => Phi s j * (Phi t j * c_w t)))).
    {
      apply sumN_ext; intros j Hj.
      replace (Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_w t)))
        with (inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * c_w t))) by ring.
      rewrite <- (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c_w t)).
      reflexivity.
    }
    rewrite Hext.
    rewrite sumN_scale_l.
    ring.
  }
  rewrite Hstep1.
  assert (Hswap :
    sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c_w t)))
    = sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c_w t)))).
  { apply sumN_comm. }
  rewrite Hswap.
  assert (Hbody : forall t : nat,
    sumN N (fun j => Phi s j * (Phi t j * c_w t))
    = sumN N (fun j => Phi s j * Phi t j) * c_w t).
  {
    intros t.
    assert (Heq :
      sumN N (fun j => Phi s j * (Phi t j * c_w t))
      = sumN N (fun j => (Phi s j * Phi t j) * c_w t)).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite Heq.
    rewrite sumN_scale_r.
    reflexivity.
  }
  assert (Hsum_eq :
    sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c_w t)))
    = sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j) * c_w t)).
  { apply sumN_ext; intros t Ht. apply Hbody. }
  rewrite Hsum_eq.
  rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
              (fun t => sumN N (fun j => Phi s j * Phi t j) * c_w t)).
  apply sumN_ext; intros t Ht; ring.
Qed.

Theorem v0160_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3) (Phi : Mat) (c_w : Vec),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = (- B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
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
                   + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
    (forall s : nat,
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_w t)))
      = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_w.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
    yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  repeat match goal with |- _ /\ _ => split end.
  - exact (proj1 H16).
  - exact (proj1 (proj2 H16)).
  - exact (proj2 (proj2 H16)).
  - intros s.
    apply step07_kernel_span_projection.
Qed.
