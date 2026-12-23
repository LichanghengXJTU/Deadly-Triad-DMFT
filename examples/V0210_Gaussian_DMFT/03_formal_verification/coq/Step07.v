From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_span_projection :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N Sdim inv_sN Phi c s.
  unfold gram_from_Phi.
  rewrite <- (sumN_scale_l N inv_sN (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))).
  assert (Hinner : forall j,
    inv_sN * (Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Sdim (fun t => (inv_sN * inv_sN) * (Phi s j * Phi t j) * c t)).
  { intros j.
    assert (Hdist : sumN Sdim (fun t => (inv_sN * inv_sN) * (Phi s j * Phi t j) * c t)
      = ((inv_sN * inv_sN) * Phi s j) * sumN Sdim (fun t => Phi t j * c t)).
    { rewrite <- (sumN_scale_l Sdim ((inv_sN * inv_sN) * Phi s j) (fun t => Phi t j * c t)).
      apply sumN_ext; intros t Ht.
      ring.
    }
    rewrite Hdist.
    ring.
  }
  rewrite (sumN_ext N
    (fun j => inv_sN * (Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t))))
    (fun j => sumN Sdim (fun t => (inv_sN * inv_sN) * (Phi s j * Phi t j) * c t))
    (fun j Hj => Hinner j)).
  rewrite (sumN_comm N Sdim (fun j t => (inv_sN * inv_sN) * (Phi s j * Phi t j) * c t)).
  apply sumN_ext; intros t Ht.
  rewrite (sumN_scale_r N (c t) (fun j => (inv_sN * inv_sN) * (Phi s j * Phi t j))).
  rewrite (sumN_scale_l N (inv_sN * inv_sN) (fun j => Phi s j * Phi t j)).
  reflexivity.
Qed.

Theorem v0210_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X4 Xhat4 : Param4)
    (Phi Psi : Mat) (c_wk c_etak : Vec),
    let X := mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4) in
    let Xhat := mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4) in
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r OP0 L0 = 0 /\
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
    (forall s : nat,
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_wk t)))
      = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_wk t)) /\
    (forall s : nat,
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * c_etak t)))
      = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_etak t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X4 Xhat4 Phi Psi c_wk c_etak.
  cbv zeta.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R
    (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
    (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) as Heq.
  cbv zeta in Heq.
  destruct Heq as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
  - intros s; apply (step07_kernel_span_projection N Sdim inv_sN Phi c_wk s).
  - intros s; apply (step07_kernel_span_projection M Sdim inv_sM Psi c_etak s).
Qed.
