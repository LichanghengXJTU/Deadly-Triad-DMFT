From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_span_inner :
  forall (S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s i : nat),
    Phi s i * (inv_sN * sumN S (fun t => Phi t i * c t))
    = inv_sN * sumN S (fun t => (Phi s i * Phi t i) * c t).
Proof.
  intros S inv_sN Phi c s i.
  transitivity (Phi s i * inv_sN * sumN S (fun t => Phi t i * c t)).
  { ring. }
  rewrite <- (sumN_scale_l S (Phi s i * inv_sN) (fun t => Phi t i * c t)).
  rewrite <- (sumN_scale_l S inv_sN (fun t => (Phi s i * Phi t i) * c t)).
  apply sumN_ext. intros t Ht. ring.
Qed.

Lemma step07_kernel_span_projection :
  forall (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN N (fun i => Phi s i * (inv_sN * sumN S (fun t => Phi t i * c t)))
    = sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N S inv_sN Phi c s.
  unfold gram_from_Phi.
  transitivity (inv_sN * sumN N (fun i => inv_sN * sumN S (fun t => (Phi s i * Phi t i) * c t))).
  { apply f_equal. apply sumN_ext. intros i Hi. apply step07_kernel_span_inner. }
  rewrite (sumN_scale_l N inv_sN (fun i => sumN S (fun t => (Phi s i * Phi t i) * c t))).
  rewrite (sumN_comm N S (fun i t => (Phi s i * Phi t i) * c t)).
  transitivity (sumN S (fun t => inv_sN * (inv_sN * sumN N (fun i => (Phi s i * Phi t i) * c t)))).
  { rewrite <- (sumN_scale_l S inv_sN (fun t => sumN N (fun i => (Phi s i * Phi t i) * c t))).
    rewrite <- (sumN_scale_l S inv_sN (fun t => inv_sN * sumN N (fun i => (Phi s i * Phi t i) * c t))).
    reflexivity. }
  apply sumN_ext. intros t Ht.
  rewrite (sumN_scale_r N (c t) (fun i => Phi s i * Phi t i)).
  ring.
Qed.

Theorem v0249_step07_causal_saddle_reduction :
  (forall (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
     inv_sN * sumN N (fun i => Phi s i * (inv_sN * sumN S (fun t => Phi t i * c t)))
     = sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t))
  /\
  (forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3),
      let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
      let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
      (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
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
                    + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))).
Proof.
  split.
  - exact step07_kernel_span_projection.
  - exact eq16_causal_saddle_traj_and_susceptibility_reduction.
Qed.
