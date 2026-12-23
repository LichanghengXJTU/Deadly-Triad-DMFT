From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_gram_projection :
  forall (Sdim N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * dot Sdim (fun t => Phi t j) c))
    = dot Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t) c.
Proof.
  intros Sdim N inv_sN Phi c s.
  unfold dot, gram_from_Phi.
  assert (H1 :
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    = (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
  { assert (Htmp :
      sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
      = inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
    { rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros j Hj.
      ring. }
    rewrite Htmp.
    ring. }
  rewrite H1.
  assert (Hinner :
    sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
    = sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)).
  { transitivity (sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
    - apply sumN_ext.
      intros j Hj.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros t Ht.
      ring.
    - rewrite sumN_comm.
      apply sumN_ext.
      intros t Ht.
      rewrite <- sumN_scale_r.
      apply sumN_ext.
      intros j Hj.
      ring. }
  rewrite Hinner.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros t Ht.
  ring.
Qed.

Theorem v0198_step07_causal_saddle_reduction :
  forall (Sdim N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param4)
    (Phi Psi : Mat) (c_w c_pi c_mu c_eta : Vec),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
    = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R
      (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
      (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
    = - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p4_w X) (p4_w Xhat)
             + LUwt * r_wtau N M KB inv_sM (p4_w Xhat) (p4_pi X) (p4_mu X)
             + LUpd * r_piD N M KB inv_sN gamma w_R (p4_w X) (p4_pi Xhat)
             + LUpt * r_pitau M KB inv_sM (p4_pi X) (p4_mu X) (p4_pi Xhat)
             + LUmd * r_muD N M KB inv_sN gamma w_R (p4_w X) (p4_mu Xhat)
             + LUmt * r_mutau M KB inv_sM (p4_pi X) (p4_mu X) (p4_mu Xhat))
      - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p4_w Xhat) (p4_w Xhat)
                 + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p4_pi Xhat) (p4_pi Xhat)
                 + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p4_mu Xhat) (p4_mu Xhat)
                 + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p4_w Xhat) (p4_pi Xhat)
                 + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p4_w Xhat) (p4_mu Xhat)
                 + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p4_pi Xhat) (p4_mu Xhat)) /\
    (forall s : nat,
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * dot Sdim (fun t => Phi t j) c_w))
      = dot Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t) c_w) /\
    (forall s : nat,
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * dot Sdim (fun t => Psi t j) c_pi))
      = dot Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t) c_pi) /\
    (forall s : nat,
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * dot Sdim (fun t => Psi t j) c_mu))
      = dot Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t) c_mu) /\
    (forall s : nat,
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * dot Sdim (fun t => Psi t j) c_eta))
      = dot Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t) c_eta).
Proof.
  intros Sdim N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi Psi c_w c_pi c_mu c_eta.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R
       (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
       (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))) as H16.
  simpl in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
  - intros s. apply step07_gram_projection.
  - intros s. apply step07_gram_projection.
  - intros s. apply step07_gram_projection.
  - intros s. apply step07_gram_projection.
Qed.
