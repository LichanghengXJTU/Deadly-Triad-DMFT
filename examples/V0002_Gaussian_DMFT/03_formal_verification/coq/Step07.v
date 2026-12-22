From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_feature_embed (Srows : nat) (inv_s : R) (Phi : Mat) (c : Vec) : Vec :=
  fun r => inv_s * sumN Srows (fun s => Phi s r * c s).

Definition Step07_kernel_span_output (Srows Nfeat : nat) (inv_s : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s => inv_s * sumN Nfeat (fun r => Phi s r * Step07_feature_embed Srows inv_s Phi c r).

Definition Step07_kernel_image (Srows Nfeat : nat) (inv_s : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s => sumN Srows (fun t => gram_from_Phi Nfeat (inv_s * inv_s) Phi s t * c t).

Lemma Step07_kernel_span_projection :
  forall (Srows Nfeat : nat) (inv_s : R) (Phi : Mat) (c : Vec) (s : nat),
    Step07_kernel_span_output Srows Nfeat inv_s Phi c s =
    Step07_kernel_image Srows Nfeat inv_s Phi c s.
Proof.
  intros Srows Nfeat inv_s Phi c s.
  unfold Step07_kernel_span_output, Step07_feature_embed,
         Step07_kernel_image, gram_from_Phi.
  rewrite <- (sumN_scale_l Nfeat inv_s
       (fun r => Phi s r * (inv_s * sumN Srows (fun t => Phi t r * c t)))).
  assert (Hinner :
    forall r,
      inv_s * (Phi s r * (inv_s * sumN Srows (fun t => Phi t r * c t))) =
      sumN Srows (fun t => inv_s * (Phi s r * (inv_s * (Phi t r * c t))))).
  { intros r.
    rewrite <- (sumN_scale_l Srows inv_s (fun t => Phi t r * c t)).
    rewrite <- (sumN_scale_l Srows (Phi s r)
                  (fun t => inv_s * (Phi t r * c t))).
    rewrite <- (sumN_scale_l Srows inv_s
                  (fun t => Phi s r * (inv_s * (Phi t r * c t)))).
    reflexivity. }
  transitivity (sumN Nfeat
    (fun r => sumN Srows
       (fun t => inv_s * (Phi s r * (inv_s * (Phi t r * c t)))))).
  - apply sumN_ext; intros r Hr; apply Hinner.
  - rewrite sumN_comm.
    apply sumN_ext; intros t Ht.
    rewrite <- (sumN_scale_l Nfeat (inv_s * inv_s)
                  (fun r => Phi s r * Phi t r)).
    rewrite <- (sumN_scale_r Nfeat (c t)
                  (fun r => (inv_s * inv_s) * (Phi s r * Phi t r))).
    apply sumN_ext; intros r Hr.
    ring.
Qed.

Theorem v0002_step07_causal_saddle_reduction :
  forall (Srows N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (c_w c_pi : Vec),
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
  ( S_collective_pair B_r OP0 L0 = 0
    /\ S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
         - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
    /\ S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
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
                  + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))
    /\ (forall s : nat,
          Step07_kernel_span_output Srows N inv_sN Phi c_w s =
          Step07_kernel_image Srows N inv_sN Phi c_w s)
    /\ (forall s : nat,
          Step07_kernel_span_output Srows M inv_sM Psi c_pi s =
          Step07_kernel_image Srows M inv_sM Psi c_pi s)
  ).
Proof.
  intros Srows N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi Psi c_w c_pi.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq16.
  cbv zeta in Heq16.
  destruct Heq16 as [Htraj [Hpair Hac]].
  cbv zeta.
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - exact Hac.
  - intros s; apply Step07_kernel_span_projection.
  - intros s; apply Step07_kernel_span_projection.
Qed.
