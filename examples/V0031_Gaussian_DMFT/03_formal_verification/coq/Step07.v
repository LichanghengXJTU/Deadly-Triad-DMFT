From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_proj (S N : nat) (inv_sqrtN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s => inv_sqrtN * sumN N
    (fun j => Phi s j * (inv_sqrtN * sumN S (fun t => Phi t j * c t))).

Lemma Step07_kernel_projection :
  forall (S N : nat) (inv_N inv_sqrtN : R) (Phi : Mat) (c : Vec),
    inv_sqrtN * inv_sqrtN = inv_N ->
    forall s : nat, (s < S)%nat ->
      Step07_proj S N inv_sqrtN Phi c s =
      sumN S (fun t => gram_from_Phi N inv_N Phi s t * c t).
Proof.
  intros S N inv_N inv_sqrtN Phi c Hsq s Hs.
  unfold Step07_proj, gram_from_Phi.
  assert (Hstep :
    sumN N (fun j => Phi s j * (inv_sqrtN * sumN S (fun t => Phi t j * c t)))
    = inv_sqrtN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t))).
  { transitivity (sumN N (fun j => inv_sqrtN * (Phi s j * sumN S (fun t => Phi t j * c t)))).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_l. }
  rewrite Hstep, <- Rmult_assoc, Hsq.
  assert (HRHS :
    sumN S (fun t => inv_N * sumN N (fun j => Phi s j * Phi t j) * c t)
    = inv_N * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t))).
  { transitivity (sumN S (fun t => inv_N * (sumN N (fun j => Phi s j * Phi t j) * c t))).
    - apply sumN_ext. intros t Ht. ring.
    - rewrite sumN_scale_l.
      transitivity (inv_N * sumN S (fun t => sumN N (fun j => (Phi s j * Phi t j) * c t))).
      + f_equal. apply sumN_ext. intros t Ht. symmetry. apply sumN_scale_r.
      + f_equal.
        rewrite (sumN_comm S N (fun t j => (Phi s j * Phi t j) * c t)).
        apply sumN_ext. intros j Hj.
        transitivity (sumN S (fun t => Phi s j * (Phi t j * c t))).
        * apply sumN_ext. intros t Ht. ring.
        * apply sumN_scale_l. }
  rewrite HRHS. reflexivity.
Qed.

Theorem v0031_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM inv_N gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (inv_sqrtN : R) (Phi : Mat) (cFeat : Vec),
    inv_sqrtN * inv_sqrtN = inv_N ->
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) /\
    (S_collective_pair B_r OP0 L0 = 0) /\
    (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
      - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
             + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
             + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                 + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                 + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
    (forall s : nat, (s < S)%nat ->
      Step07_proj S N inv_sqrtN Phi cFeat s =
      sumN S (fun t => gram_from_Phi N inv_N Phi s t * cFeat t)).
Proof.
  intros N M S KB B_r inv_sN inv_sM inv_N gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat inv_sqrtN Phi cFeat Hsq.
  cbn zeta.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Hred.
  cbn zeta in Hred.
  destruct Hred as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
  - intros s Hs.
    exact (Step07_kernel_projection S N inv_N inv_sqrtN Phi cFeat Hsq s Hs).
Qed.
