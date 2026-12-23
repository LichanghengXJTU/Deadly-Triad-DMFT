From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_param3_of_param4 (X : Param4) : Param3 :=
  mkParam3 (p4_w X) (p4_pi X) (p4_mu X).

Lemma step07_gram_span_projection :
  forall (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (t : nat),
    inv_sN * sumN N
      (fun j => Phi t j *
        (inv_sN * sumN S (fun s => Phi s j * c s)))
    = sumN S
        (fun s => gram_from_Phi N (inv_sN * inv_sN) Phi t s * c s).
Proof.
  intros N S inv_sN Phi c t.
  assert (Hpull :
    sumN N (fun j => Phi t j * (inv_sN * sumN S (fun s => Phi s j * c s)))
    = inv_sN * sumN N (fun j => Phi t j * sumN S (fun s => Phi s j * c s))).
  { transitivity
      (sumN N (fun j => inv_sN * (Phi t j * sumN S (fun s => Phi s j * c s)))).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_l. }
  rewrite Hpull. clear Hpull.
  assert (Hsumj :
    sumN N (fun j => Phi t j * sumN S (fun s => Phi s j * c s))
    = sumN N (fun j => sumN S (fun s => (Phi s j * Phi t j) * c s))).
  { apply sumN_ext. intros j Hj.
    rewrite <- sumN_scale_l.
    apply sumN_ext. intros s Hs. ring. }
  rewrite Hsumj. clear Hsumj.
  rewrite (sumN_comm N S (fun j s => (Phi s j * Phi t j) * c s)).
  assert (Hsums :
    sumN S (fun s => sumN N (fun j => (Phi s j * Phi t j) * c s))
    = sumN S (fun s => (sumN N (fun j => Phi s j * Phi t j)) * c s)).
  { apply sumN_ext. intros s Hs. apply sumN_scale_r. }
  rewrite Hsums. clear Hsums.
  unfold gram_from_Phi.
  assert (Hswap :
    sumN S (fun s => (sumN N (fun j => Phi s j * Phi t j)) * c s)
    = sumN S (fun s => (sumN N (fun j => Phi t j * Phi s j)) * c s)).
  { apply sumN_ext. intros s Hs.
    assert (Hinner :
      sumN N (fun j => Phi s j * Phi t j)
      = sumN N (fun j => Phi t j * Phi s j)).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hinner. reflexivity. }
  rewrite Hswap. clear Hswap.
  assert (Hfactor :
    sumN S (fun s => ((inv_sN * inv_sN) * sumN N (fun j => Phi t j * Phi s j)) * c s)
    = (inv_sN * inv_sN) *
      sumN S (fun s => (sumN N (fun j => Phi t j * Phi s j)) * c s)).
  { transitivity
      (sumN S (fun s => (inv_sN * inv_sN) *
        ((sumN N (fun j => Phi t j * Phi s j)) * c s))).
    - apply sumN_ext. intros s Hs. ring.
    - apply sumN_scale_l. }
  rewrite Hfactor. clear Hfactor.
  ring.
Qed.

Theorem v0236_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param4) (Phi Psi : Mat)
    (c_wv c_piv c_muv c_etav : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R
      (step07_param3_of_param4 X) (step07_param3_of_param4 Xhat)
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r * (
          LUwd * r_wD N KB inv_sN gamma w_R (p_w (step07_param3_of_param4 X)) (p_w (step07_param3_of_param4 Xhat))
        + LUwt * r_wtau N M KB inv_sM (p_w (step07_param3_of_param4 Xhat)) (p_pi (step07_param3_of_param4 X)) (p_mu (step07_param3_of_param4 X))
        + LUpd * r_piD N M KB inv_sN gamma w_R (p_w (step07_param3_of_param4 X)) (p_pi (step07_param3_of_param4 Xhat))
        + LUpt * r_pitau M KB inv_sM (p_pi (step07_param3_of_param4 X)) (p_mu (step07_param3_of_param4 X)) (p_pi (step07_param3_of_param4 Xhat))
        + LUmd * r_muD N M KB inv_sN gamma w_R (p_w (step07_param3_of_param4 X)) (p_mu (step07_param3_of_param4 Xhat))
        + LUmt * r_mutau M KB inv_sM (p_pi (step07_param3_of_param4 X)) (p_mu (step07_param3_of_param4 X)) (p_mu (step07_param3_of_param4 Xhat)))
      - (1 / 2) * (
          kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w (step07_param3_of_param4 Xhat)) (p_w (step07_param3_of_param4 Xhat))
        + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi (step07_param3_of_param4 Xhat)) (p_pi (step07_param3_of_param4 Xhat))
        + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu (step07_param3_of_param4 Xhat)) (p_mu (step07_param3_of_param4 Xhat))
        + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w (step07_param3_of_param4 Xhat)) (p_pi (step07_param3_of_param4 Xhat))
        + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w (step07_param3_of_param4 Xhat)) (p_mu (step07_param3_of_param4 Xhat))
        + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi (step07_param3_of_param4 Xhat)) (p_mu (step07_param3_of_param4 Xhat))) /\
    (forall t : nat,
      inv_sN * sumN N (fun j => Phi t j *
        (inv_sN * sumN S (fun s => Phi s j * c_wv s))) =
      sumN S (fun s => gram_from_Phi N (inv_sN * inv_sN) Phi t s * c_wv s)) /\
    (forall t : nat,
      inv_sM * sumN M (fun j => Psi t j *
        (inv_sM * sumN S (fun s => Psi s j * c_piv s))) =
      sumN S (fun s => gram_from_Phi M (inv_sM * inv_sM) Psi t s * c_piv s)) /\
    (forall t : nat,
      inv_sM * sumN M (fun j => Psi t j *
        (inv_sM * sumN S (fun s => Psi s j * c_muv s))) =
      sumN S (fun s => gram_from_Phi M (inv_sM * inv_sM) Psi t s * c_muv s)) /\
    (forall t : nat,
      inv_sM * sumN M (fun j => Psi t j *
        (inv_sM * sumN S (fun s => Psi s j * c_etav s))) =
      sumN S (fun s => gram_from_Phi M (inv_sM * inv_sM) Psi t s * c_etav s)).
Proof.
  intros N M S KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi Psi
         c_wv c_piv c_muv c_etav.
  destruct
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R
       (step07_param3_of_param4 X) (step07_param3_of_param4 Xhat))
    as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - intros t. exact (step07_gram_span_projection N S inv_sN Phi c_wv t).
  - intros t. exact (step07_gram_span_projection M S inv_sM Psi c_piv t).
  - intros t. exact (step07_gram_span_projection M S inv_sM Psi c_muv t).
  - intros t. exact (step07_gram_span_projection M S inv_sM Psi c_etav t).
Qed.
