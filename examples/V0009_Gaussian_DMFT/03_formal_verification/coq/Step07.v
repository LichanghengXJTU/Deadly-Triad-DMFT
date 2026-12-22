From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_w_of_c (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_sN * sumN Sdim (fun s => Phi s j * c s).

Definition step07_V_from_Phi_w (N Sdim : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun i => inv_sN * sumN N (fun j => Phi i j * w j).

Lemma step07_kernel_span_w :
  forall (N Sdim : nat) (inv_sN : R) (A : Mat) (c : Vec) (i : nat),
    (i < Sdim)%nat ->
    step07_V_from_Phi_w N Sdim inv_sN A (step07_w_of_c N Sdim inv_sN A c) i =
    sumN Sdim (fun s => gram_from_Phi N (inv_sN * inv_sN) A i s * c s).
Proof.
  intros N Sdim inv_sN A c i Hi.
  unfold step07_V_from_Phi_w, step07_w_of_c, gram_from_Phi.
  assert (H1 :
    sumN N (fun j : nat => A i j * (inv_sN * sumN Sdim (fun s : nat => A s j * c s))) =
    sumN N (fun j : nat => inv_sN * (A i j * sumN Sdim (fun s : nat => A s j * c s)))).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite H1.
  rewrite (sumN_scale_l N inv_sN
    (fun j : nat => A i j * sumN Sdim (fun s : nat => A s j * c s))).
  replace
    (inv_sN * (inv_sN * sumN N
      (fun j : nat => A i j * sumN Sdim (fun s : nat => A s j * c s))))
    with
    ((inv_sN * inv_sN) * sumN N
      (fun j : nat => A i j * sumN Sdim (fun s : nat => A s j * c s)))
    by ring.
  assert (H2a :
    sumN N (fun j : nat => A i j * sumN Sdim (fun s : nat => A s j * c s)) =
    sumN N (fun j : nat => sumN Sdim (fun s : nat => A i j * (A s j * c s)))).
  { apply sumN_ext; intros j Hj.
    symmetry. apply sumN_scale_l. }
  assert (H2 :
    sumN N (fun j : nat => A i j * sumN Sdim (fun s : nat => A s j * c s)) =
    sumN Sdim (fun s : nat => sumN N (fun j : nat => A i j * (A s j * c s)))).
  { rewrite H2a. apply sumN_comm. }
  rewrite H2.
  rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
    (fun s : nat => sumN N (fun j : nat => A i j * (A s j * c s)))).
  apply sumN_ext; intros s Hs.
  assert (Hinner :
    sumN N (fun j : nat => A i j * (A s j * c s)) =
    sumN N (fun j : nat => (A i j * A s j) * c s)).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite Hinner.
  rewrite (sumN_scale_r N (c s) (fun j : nat => A i j * A s j)).
  ring.
Qed.

Theorem v0009_step07_causal_saddle_reduction
  (N M Sdim : nat) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
  (LUwd LUwt LUpd LUpt LUmd LUmt : R)
  (w_R : Vec) (X Xhat : Param3)
  (Phi Psi : Mat) (cw_vec cpi_vec : Vec) :
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
  = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
  /\
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
  /\
  S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
  = - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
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
  /\
  (forall i : nat, (i < Sdim)%nat ->
    step07_V_from_Phi_w N Sdim inv_sN Phi
      (step07_w_of_c N Sdim inv_sN Phi cw_vec) i =
    sumN Sdim (fun s => gram_from_Phi N (inv_sN * inv_sN) Phi i s * cw_vec s))
  /\
  (forall i : nat, (i < Sdim)%nat ->
    step07_V_from_Phi_w M Sdim inv_sM Psi
      (step07_w_of_c M Sdim inv_sM Psi cpi_vec) i =
    sumN Sdim (fun s => gram_from_Phi M (inv_sM * inv_sM) Psi i s * cpi_vec s)).
Proof.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat split.
  - exact Htraj.
  - exact Hpair.
  - exact HAC.
  - intros i Hi. exact (step07_kernel_span_w N Sdim inv_sN Phi cw_vec i Hi).
  - intros i Hi. exact (step07_kernel_span_w M Sdim inv_sM Psi cpi_vec i Hi).
Qed.
