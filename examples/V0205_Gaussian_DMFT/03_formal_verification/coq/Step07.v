From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_w (N : nat) (Phi : Mat) (c : Vec) (invs : R) : Vec :=
  fun j : nat => invs * sumN N (fun s : nat => Phi s j * c s).

Definition step07_V (N : nat) (Phi : Mat) (c : Vec) (invs : R) : Vec :=
  fun s : nat => invs * sumN N (fun j : nat => Phi s j * step07_w N Phi c invs j).

Lemma step07_kernel_projection :
  forall (N : nat) (Phi : Mat) (c : Vec) (invs inv_N : R),
    invs * invs = inv_N ->
    forall s : nat,
      step07_V N Phi c invs s =
      sumN N (fun t : nat => gram_from_Phi N inv_N Phi s t * c t).
Proof.
  intros N Phi c invs inv_N Hinv s.
  unfold step07_V, step07_w, gram_from_Phi.
  assert (Hinside :
    sumN N (fun j : nat => Phi s j * (invs * sumN N (fun t0 : nat => Phi t0 j * c t0)))
    = invs * sumN N (fun j : nat => Phi s j * sumN N (fun t0 : nat => Phi t0 j * c t0))).
  { transitivity (sumN N (fun j : nat => invs * (Phi s j * sumN N (fun t0 : nat => Phi t0 j * c t0)))).
    - apply sumN_ext; intros j Hj. ring.
    - rewrite sumN_scale_l. reflexivity. }
  rewrite Hinside.
  assert (Hright :
    sumN N (fun t : nat => (inv_N * sumN N (fun j : nat => Phi s j * Phi t j)) * c t)
    = inv_N * sumN N (fun t : nat => (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { transitivity (sumN N (fun t : nat => inv_N * ((sumN N (fun j : nat => Phi s j * Phi t j)) * c t))).
    - apply sumN_ext; intros t Ht. ring.
    - rewrite sumN_scale_l. reflexivity. }
  rewrite Hright.
  assert (Hswap :
    sumN N (fun j : nat => Phi s j * sumN N (fun t0 : nat => Phi t0 j * c t0))
    = sumN N (fun t : nat => (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
  { transitivity (sumN N (fun j : nat => sumN N (fun t0 : nat => Phi s j * (Phi t0 j * c t0)))).
    - apply sumN_ext; intros j Hj. symmetry. apply sumN_scale_l.
    - transitivity (sumN N (fun t : nat => sumN N (fun j : nat => Phi s j * (Phi t j * c t)))).
      + apply sumN_comm.
      + apply sumN_ext; intros t Ht.
        transitivity (sumN N (fun j : nat => (Phi s j * Phi t j) * c t)).
        * apply sumN_ext; intros j Hj. ring.
        * apply sumN_scale_r. }
  rewrite Hswap.
  rewrite <- Hinv.
  ring.
Qed.

Theorem v0205_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (c_w c_pi c_mu : Vec)
    (inv_N inv_M invs_w invs_m : R),
    invs_w * invs_w = inv_N ->
    invs_m * invs_m = inv_M ->
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
         - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
    /\ S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
         - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
                + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
                + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
         - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                    + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                    + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))
    /\ (forall s : nat, (s < N)%nat -> step07_V N Phi c_w invs_w s =
          sumN N (fun t : nat => gram_from_Phi N inv_N Phi s t * c_w t))
    /\ (forall s : nat, (s < M)%nat -> step07_V M Psi c_pi invs_m s =
          sumN M (fun t : nat => gram_from_Phi M inv_M Psi s t * c_pi t))
    /\ (forall s : nat, (s < M)%nat -> step07_V M Psi c_mu invs_m s =
          sumN M (fun t : nat => gram_from_Phi M inv_M Psi s t * c_mu t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi Psi c_w c_pi c_mu inv_N inv_M invs_w invs_m Hinv_w Hinv_m.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq16.
  cbv zeta in Heq16.
  destruct Heq16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - intros s Hs.
    exact (step07_kernel_projection N Phi c_w invs_w inv_N Hinv_w s).
  - intros s Hs.
    exact (step07_kernel_projection M Psi c_pi invs_m inv_M Hinv_m s).
  - intros s Hs.
    exact (step07_kernel_projection M Psi c_mu invs_m inv_M Hinv_m s).
Qed.
