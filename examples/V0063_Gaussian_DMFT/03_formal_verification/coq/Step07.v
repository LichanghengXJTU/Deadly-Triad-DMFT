From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_kernel_span_scalar :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t))) =
    sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros N Sdim inv_sN Phi c s.
  unfold gram_from_Phi.
  transitivity
    (sumN N (fun j =>
       sumN Sdim (fun t => (inv_sN * inv_sN) * (Phi s j * Phi t j) * c t))).
  {
    rewrite <- sumN_scale_l.
    apply sumN_ext; intros j Hj.
    repeat rewrite <- sumN_scale_l.
    apply sumN_ext; intros t Ht.
    ring.
  }
  rewrite sumN_comm.
  apply sumN_ext; intros t Ht.
  rewrite sumN_scale_r.
  rewrite sumN_scale_l.
  reflexivity.
Qed.

Theorem v0063_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param4)
    (Phi : Mat) (c_w : Vec) (s : nat),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R
      (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
      (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p4_w X) (p4_w Xhat) +
               LUwt * r_wtau N M KB inv_sM (p4_w Xhat) (p4_pi X) (p4_mu X) +
               LUpd * r_piD N M KB inv_sN gamma w_R (p4_w X) (p4_pi Xhat) +
               LUpt * r_pitau M KB inv_sM (p4_pi X) (p4_mu X) (p4_pi Xhat) +
               LUmd * r_muD N M KB inv_sN gamma w_R (p4_w X) (p4_mu Xhat) +
               LUmt * r_mutau M KB inv_sM (p4_pi X) (p4_mu X) (p4_mu Xhat)) -
      (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p4_w Xhat) (p4_w Xhat) +
                 kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p4_pi Xhat) (p4_pi Xhat) +
                 kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p4_mu Xhat) (p4_mu Xhat) +
                 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p4_w Xhat) (p4_pi Xhat) +
                 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p4_w Xhat) (p4_mu Xhat) +
                 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p4_pi Xhat) (p4_mu Xhat)) /\
    (inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_w t))) =
     sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_w s.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R
       (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
       (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hcol HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hcol.
  - simpl in HAC. exact HAC.
  - apply Step07_kernel_span_scalar.
Qed.
