From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_feature_vec (Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j : nat => inv_sN * sumN Sdim (fun t : nat => Phi t j * c t).

Definition step07_proj_vec (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s : nat =>
    inv_sN * sumN N (fun j : nat => Phi s j * step07_feature_vec Sdim inv_sN Phi c j).

Definition step07_kernel_apply (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s : nat =>
    sumN Sdim (fun t : nat => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).

Lemma step07_kernel_span_identity :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_proj_vec N Sdim inv_sN Phi c s =
    step07_kernel_apply N Sdim inv_sN Phi c s.
Proof.
  intros N Sdim inv_sN Phi c s.
  unfold step07_proj_vec, step07_kernel_apply, gram_from_Phi, step07_feature_vec.
  assert (H1 :
    sumN N (fun j : nat =>
      Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
    = sumN N (fun j : nat =>
      inv_sN * sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t))).
  { apply sumN_ext. intros j Hj.
    assert (Hinner :
      sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t)
      = Phi s j * sumN Sdim (fun t : nat => Phi t j * c t)).
    { assert (Hinner' :
        sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t)
        = sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t))).
      { apply sumN_ext. intros t Ht. ring. }
      rewrite Hinner'. apply sumN_scale_l. }
    rewrite Hinner. ring. }
  rewrite H1.
  rewrite sumN_scale_l.
  assert (Hassoc :
    inv_sN * (inv_sN * sumN N (fun j : nat =>
      sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t)))
    = (inv_sN * inv_sN) * sumN N (fun j : nat =>
      sumN Sdim (fun t : nat => (Phi s j * Phi t j) * c t))).
  { ring. }
  rewrite Hassoc.
  rewrite sumN_comm.
  assert (H2 :
    sumN Sdim (fun t : nat =>
      sumN N (fun j : nat => (Phi s j * Phi t j) * c t))
    = sumN Sdim (fun t : nat =>
      (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { apply sumN_ext. intros t Ht. apply sumN_scale_r. }
  rewrite H2.
  assert (Hmid :
    (inv_sN * inv_sN) * sumN Sdim (fun t : nat =>
      (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)
    = sumN Sdim (fun t : nat =>
      (inv_sN * inv_sN) *
        ((sumN N (fun j : nat => Phi s j * Phi t j)) * c t))).
  { symmetry. apply sumN_scale_l. }
  rewrite Hmid.
  apply sumN_ext. intros t Ht. ring.
Qed.

Theorem v0171_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (c_w c_pi c_mu c_eta : Vec),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
    /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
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
    /\
    (forall s : nat,
       step07_proj_vec N Sdim inv_sN Phi c_w s =
       step07_kernel_apply N Sdim inv_sN Phi c_w s /\
       step07_proj_vec M Sdim inv_sM Psi c_pi s =
       step07_kernel_apply M Sdim inv_sM Psi c_pi s /\
       step07_proj_vec M Sdim inv_sM Psi c_mu s =
       step07_kernel_apply M Sdim inv_sM Psi c_mu s /\
       step07_proj_vec M Sdim inv_sM Psi c_eta s =
       step07_kernel_apply M Sdim inv_sM Psi c_eta s).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi Psi c_w c_pi c_mu c_eta.
  destruct
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
       yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
  - intros s.
    repeat match goal with |- _ /\ _ => split end.
    + apply step07_kernel_span_identity.
    + apply step07_kernel_span_identity.
    + apply step07_kernel_span_identity.
    + apply step07_kernel_span_identity.
Qed.
