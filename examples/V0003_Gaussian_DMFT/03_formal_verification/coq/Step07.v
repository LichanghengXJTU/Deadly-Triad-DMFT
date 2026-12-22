From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_embed (N : nat) (invs : R) (Phi : Mat) (coeff : Vec) : Vec :=
  fun j : nat => invs * sumN N (fun s : nat => coeff s * Phi s j).

Definition step07_reconstruct (N : nat) (invs : R) (Phi : Mat) (coeff : Vec) : Vec :=
  fun t : nat => invs * sumN N (fun j : nat => Phi t j * step07_embed N invs Phi coeff j).

Lemma step07_kernel_span_projection :
  forall (N : nat) (invs inv_N : R) (Phi : Mat) (coeff : Vec),
    invs * invs = inv_N ->
    forall t : nat,
      step07_reconstruct N invs Phi coeff t =
      sumN N (fun s : nat => gram_from_Phi N inv_N Phi t s * coeff s).
Proof.
  intros N invs inv_N Phi coeff Hinv t.
  unfold step07_reconstruct, step07_embed, gram_from_Phi.
  rewrite <- (sumN_scale_l N invs
    (fun j : nat => Phi t j * (invs * sumN N (fun s : nat => coeff s * Phi s j)))).
  assert (Hlhs :
    sumN N (fun j : nat => invs * (Phi t j * (invs * sumN N (fun s : nat => coeff s * Phi s j)))) =
    sumN N (fun j : nat => inv_N * (Phi t j * sumN N (fun s : nat => coeff s * Phi s j)))).
  { apply sumN_ext. intros j Hj. rewrite <- Hinv. ring. }
  rewrite Hlhs.
  assert (H2 :
    sumN N (fun j : nat => inv_N * (Phi t j * sumN N (fun s : nat => coeff s * Phi s j))) =
    sumN N (fun j : nat => inv_N * sumN N (fun s : nat => Phi t j * (coeff s * Phi s j)))).
  { apply sumN_ext. intros j Hj.
    rewrite <- (sumN_scale_l N (Phi t j) (fun s : nat => coeff s * Phi s j)).
    reflexivity. }
  rewrite H2.
  assert (H3 :
    sumN N (fun j : nat => inv_N * sumN N (fun s : nat => Phi t j * (coeff s * Phi s j))) =
    sumN N (fun j : nat => sumN N (fun s : nat => inv_N * (Phi t j * (coeff s * Phi s j))))).
  { apply sumN_ext. intros j Hj.
    rewrite <- (sumN_scale_l N inv_N (fun s : nat => Phi t j * (coeff s * Phi s j))).
    reflexivity. }
  rewrite H3.
  rewrite sumN_comm.
  apply sumN_ext. intros s Hs.
  transitivity (sumN N (fun j : nat => (inv_N * (Phi t j * Phi s j)) * coeff s)).
  - apply sumN_ext. intros j Hj. ring.
  - rewrite sumN_scale_r, sumN_scale_l. reflexivity.
Qed.

Theorem v0003_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (coeff : Vec) (invs inv_N : R),
    invs * invs = inv_N ->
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
             + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
    (forall t : nat,
      step07_reconstruct N invs Phi coeff t =
      sumN N (fun s : nat => gram_from_Phi N inv_N Phi t s * coeff s)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi coeff invs inv_N Hinv.
  destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - intros t. exact (step07_kernel_span_projection N invs inv_N Phi coeff Hinv t).
Qed.
