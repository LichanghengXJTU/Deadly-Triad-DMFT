From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_kernel_span_projection :
  forall (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t))) =
    sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N S inv_sN Phi c s.
  assert (H1 : sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t))) =
               sumN N (fun j => inv_sN * (Phi s j * sumN S (fun t => Phi t j * c t)))).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite H1.
  rewrite sumN_scale_l.
  assert (Hassoc : inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t))) =
                    (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t))).
  { ring. }
  rewrite Hassoc.
  assert (Hinner : sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t)) =
                   sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext; intros j Hj.
    symmetry. apply sumN_scale_l. }
  rewrite Hinner.
  rewrite (sumN_comm N S (fun j t => Phi s j * (Phi t j * c t))).
  assert (Hcrossterm : forall t, sumN N (fun j => Phi s j * (Phi t j * c t)) =
                                  sumN N (fun j => Phi s j * Phi t j) * c t).
  { intro t.
    assert (Htmp : sumN N (fun j => Phi s j * (Phi t j * c t)) =
                   sumN N (fun j => (Phi s j * Phi t j) * c t)).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite Htmp. rewrite sumN_scale_r. reflexivity. }
  replace (sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))))
    with (sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
  2: { apply sumN_ext; intros t Ht; symmetry; exact (Hcrossterm t). }
  assert (HR : sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t) =
               (inv_sN * inv_sN) * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
  { unfold gram_from_Phi.
    assert (Htmp : sumN S (fun t => ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi t j)) * c t) =
                    sumN S (fun t => (inv_sN * inv_sN) * ((sumN N (fun j => Phi s j * Phi t j)) * c t))).
    { apply sumN_ext; intros t Ht; ring. }
    rewrite Htmp.
    rewrite sumN_scale_l.
    reflexivity. }
  rewrite HR.
  reflexivity.
Qed.

Theorem v0014_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param4)
         (Phi Psi : Mat) (cW cP cE : Vec),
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
    (forall s, (s < S)%nat ->
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * cW t))) =
      sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cW t)) /\
    (forall s, (s < S)%nat ->
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN S (fun t => Psi t j * cP t))) =
      sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cP t)) /\
    (forall s, (s < S)%nat ->
      inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN S (fun t => Psi t j * cE t))) =
      sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cE t)).
Proof.
  intros N M S KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Phi Psi cW cP cE.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R
       (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
       (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
  - intros s Hs. exact (Step07_kernel_span_projection N S inv_sN Phi cW s).
  - intros s Hs. exact (Step07_kernel_span_projection M S inv_sM Psi cP s).
  - intros s Hs. exact (Step07_kernel_span_projection M S inv_sM Psi cE s).
Qed.
