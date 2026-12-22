From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import
  Step01_03_MicroFGF_Dirac_Fourier
  Step04_06_GaussFeature_OP_MacroAction
  Step07_08_Saddle_Causality_HST
  Step09_10_TiltedWick_ClosedEvolution
  Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_proj_vec (N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s =>
    inv_sN *
    sumN N (fun j => Phi s j * (inv_sN * sumN N (fun t => Phi t j * c t))).

Lemma Step07_kernel_projection :
  forall (N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    Step07_proj_vec N inv_sN Phi c s =
    sumN N (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N inv_sN Phi c s.
  unfold Step07_proj_vec, gram_from_Phi.
  assert (H1 : inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN N (fun t => Phi t j * c t))) =
               (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * c t))).
  { transitivity (inv_sN * sumN N (fun j => inv_sN * (Phi s j * sumN N (fun t => Phi t j * c t)))).
    - apply f_equal; apply sumN_ext; intros j Hj; ring.
    - rewrite sumN_scale_l; ring. }
  rewrite H1.
  assert (H2 : sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * c t)) =
               sumN N (fun j => sumN N (fun t => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext; intros j Hj; rewrite sumN_scale_l; ring. }
  rewrite H2.
  rewrite (sumN_comm N N (fun j t => Phi s j * (Phi t j * c t))).
  assert (H3 : (inv_sN * inv_sN) * sumN N (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) =
               sumN N (fun t => (inv_sN * inv_sN) * sumN N (fun j => Phi s j * (Phi t j * c t)))).
  { rewrite <- sumN_scale_l; reflexivity. }
  rewrite H3.
  apply sumN_ext; intros t Ht.
  assert (H4 : sumN N (fun j => Phi s j * (Phi t j * c t)) = sumN N (fun j => (Phi s j * Phi t j) * c t)).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite H4.
  rewrite sumN_scale_r.
  ring.
Qed.

Theorem v0052_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
     yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi_w Phi_pi : Mat) (c_w c_pi : Vec),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    S_collective_pair B_r OP0 L0 = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      - (1 / 2) *
        (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu
      w_R X Xhat OP0 L0 =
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
    (forall s : nat,
       Step07_proj_vec N inv_sN Phi_w c_w s =
       sumN N (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi_w s t * c_w t)) /\
    (forall s : nat,
       Step07_proj_vec M inv_sM Phi_pi c_pi s =
       sumN M (fun t => gram_from_Phi M (inv_sM * inv_sM) Phi_pi s t * c_pi t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi_w Phi_pi c_w c_pi.
  cbv zeta.
  assert (H16 :=
    eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
      yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat).
  cbv zeta in H16.
  destruct H16 as [Htraj [Hcoll Hac]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hcoll.
  - exact Htraj.
  - exact Hac.
  - intros s. apply Step07_kernel_projection.
  - intros s. apply Step07_kernel_projection.
Qed.
