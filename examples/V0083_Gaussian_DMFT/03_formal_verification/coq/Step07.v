From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_projection
  (N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat) :
  inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN N (fun i => Phi i j * c i)))
  = sumN N (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  unfold gram_from_Phi.
  transitivity ((inv_sN * inv_sN) *
    sumN N (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
  - assert (H1 : sumN N (fun j => Phi s j * (inv_sN * sumN N (fun i => Phi i j * c i)))
                   = inv_sN * sumN N (fun j => Phi s j * sumN N (fun i => Phi i j * c i))).
    { rewrite <- sumN_scale_l. apply sumN_ext. intros j Hj. ring. }
    rewrite H1.
    assert (Hswap : sumN N (fun j => Phi s j * sumN N (fun i => Phi i j * c i))
                   = sumN N (fun i => (sumN N (fun j => Phi s j * Phi i j)) * c i)).
    { transitivity (sumN N (fun j => sumN N (fun i => Phi s j * (Phi i j * c i)))).
      - apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l.
      - rewrite sumN_comm. apply sumN_ext. intros i Hi.
        transitivity (sumN N (fun j => (Phi s j * Phi i j) * c i)).
        + apply sumN_ext. intros j Hj. ring.
        + rewrite sumN_scale_r. reflexivity. }
    rewrite Hswap. ring.
  - symmetry.
    transitivity (sumN N (fun t => (inv_sN * inv_sN) *
      ((sumN N (fun j => Phi s j * Phi t j)) * c t))).
    + apply sumN_ext. intros t Ht. ring.
    + rewrite sumN_scale_l. reflexivity.
Qed.

Theorem v0083_step07_causal_saddle_reduction
  (N M : nat) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
  (LUwd LUwt LUpd LUpt LUmd LUmt : R)
  (w_R : Vec) (X Xhat : Param3)
  (Phi : Mat) (cv : Vec) :
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
  S_collective_pair B_r OP0 L0 = 0 /\
  (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
     - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) /\
  (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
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
                  + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
  (forall s : nat,
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN N (fun i => Phi i j * cv i)))
      = sumN N (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cv t)).
Proof.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  cbv zeta.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - intros s. apply step07_kernel_projection.
Qed.
