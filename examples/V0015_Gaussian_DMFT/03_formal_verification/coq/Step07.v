From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_v0015_gram_projection :
  forall (num row : nat) (inv : R) (Phi : Mat) (c : Vec) (s : nat),
    inv * sumN num (fun j => Phi s j * (inv * sumN row (fun t => Phi t j * c t)))
    = sumN row (fun t => gram_from_Phi num (inv * inv) Phi s t * c t).
Proof.
  intros num row inv Phi c s.
  unfold gram_from_Phi.
  transitivity
    (inv * sumN num
       (fun j => inv * (Phi s j * sumN row (fun t => Phi t j * c t)))).
  { apply Rmult_eq_compat_l. apply sumN_ext. intros j Hj. ring. }
  transitivity
    (inv * (inv * sumN num
       (fun j => Phi s j * sumN row (fun t => Phi t j * c t)))).
  { rewrite sumN_scale_l. reflexivity. }
  transitivity
    (inv * inv * sumN num
       (fun j => Phi s j * sumN row (fun t => Phi t j * c t))).
  { ring. }
  assert (Hdist :
    sumN num (fun j => Phi s j * sumN row (fun t => Phi t j * c t))
    = sumN num
        (fun j => sumN row (fun t => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
  transitivity
    (inv * inv * sumN num
       (fun j => sumN row (fun t => Phi s j * (Phi t j * c t)))).
  { rewrite Hdist. reflexivity. }
  transitivity
    (inv * inv * sumN row
       (fun t => sumN num (fun j => Phi s j * (Phi t j * c t)))).
  { rewrite sumN_comm. reflexivity. }
  transitivity
    (sumN row
       (fun t => inv * inv *
          sumN num (fun j => Phi s j * (Phi t j * c t)))).
  { symmetry. apply sumN_scale_l. }
  transitivity
    (sumN row
       (fun t => inv * inv *
          (sumN num (fun j => Phi s j * Phi t j) * c t))).
  { apply sumN_ext. intros t Ht.
    assert (Hsc :
      sumN num (fun j => Phi s j * (Phi t j * c t))
      = sumN num (fun j => (Phi s j * Phi t j) * c t)).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hsc. rewrite sumN_scale_r. ring. }
  transitivity
    (sumN row
       (fun t => (inv * inv * sumN num (fun j => Phi s j * Phi t j)) * c t)).
  { apply sumN_ext. intros t Ht. ring. }
  reflexivity.
Qed.

Theorem v0015_step07_causal_saddle_reduction :
  forall (N M nS : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (c_w c_pi c_eta : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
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
      inv_sN * sumN N
        (fun j => Phi s j *
          (inv_sN * sumN nS (fun t => Phi t j * c_w t)))
      = sumN nS
          (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t)) /\
    (forall s : nat,
      inv_sM * sumN M
        (fun j => Psi s j *
          (inv_sM * sumN nS (fun t => Psi t j * c_pi t)))
      = sumN nS
          (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_pi t)) /\
    (forall s : nat,
      inv_sM * sumN M
        (fun j => Psi s j *
          (inv_sM * sumN nS (fun t => Psi t j * c_eta t)))
      = sumN nS
          (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_eta t)).
Proof.
  intros.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - intros s. apply Step07_v0015_gram_projection.
  - intros s. apply Step07_v0015_gram_projection.
  - intros s. apply Step07_v0015_gram_projection.
Qed.
