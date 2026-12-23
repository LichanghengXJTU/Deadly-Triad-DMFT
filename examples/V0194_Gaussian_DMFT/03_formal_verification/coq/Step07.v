From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0194_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (Sdim : nat) (inv_N : R) (C4 : Param4) (s : nat),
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
    (inv_N * sumN N (fun j => Phi s j * dot Sdim (fun t => Phi t j) (p4_w C4)) =
       dot Sdim (fun t => gram_from_Phi N inv_N Phi s t) (p4_w C4)) /\
    (inv_N * sumN N (fun j => Phi s j * dot Sdim (fun t => Phi t j) (p4_pi C4)) =
       dot Sdim (fun t => gram_from_Phi N inv_N Phi s t) (p4_pi C4)) /\
    (inv_N * sumN N (fun j => Phi s j * dot Sdim (fun t => Phi t j) (p4_mu C4)) =
       dot Sdim (fun t => gram_from_Phi N inv_N Phi s t) (p4_mu C4)) /\
    (inv_N * sumN N (fun j => Phi s j * dot Sdim (fun t => Phi t j) (p4_aux C4)) =
       dot Sdim (fun t => gram_from_Phi N inv_N Phi s t) (p4_aux C4)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi Sdim inv_N C4 s.
  assert (H16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat).
  cbv zeta in H16.
  destruct H16 as [Htraj [Hscoll HSAC]].
  assert (Hproj : forall (c : Vec) (s0 : nat),
    inv_N * sumN N (fun j => Phi s0 j * dot Sdim (fun t => Phi t j) c) =
    dot Sdim (fun t => gram_from_Phi N inv_N Phi s0 t) c).
  { intros c s0.
    unfold gram_from_Phi, dot; cbn beta.
    assert (HR :
      sumN Sdim (fun t : nat =>
        (inv_N * sumN N (fun j : nat => Phi s0 j * Phi t j)) * c t)
      = inv_N * sumN Sdim (fun t : nat =>
        (sumN N (fun j : nat => Phi s0 j * Phi t j)) * c t)).
    { transitivity
        (sumN Sdim (fun t : nat =>
          inv_N * ((sumN N (fun j : nat => Phi s0 j * Phi t j)) * c t))).
      - apply sumN_ext; intros t Ht; ring.
      - apply sumN_scale_l. }
    rewrite HR.
    apply (f_equal (fun z : R => inv_N * z)).
    transitivity
      (sumN N (fun j : nat =>
        sumN Sdim (fun t : nat => Phi s0 j * (Phi t j * c t)))).
    { apply sumN_ext; intros j Hj. symmetry. apply sumN_scale_l. }
    transitivity
      (sumN Sdim (fun t : nat =>
        sumN N (fun j : nat => Phi s0 j * (Phi t j * c t)))).
    { apply sumN_comm. }
    apply sumN_ext; intros t Ht.
    transitivity
      (sumN N (fun j : nat => (Phi s0 j * Phi t j) * c t)).
    { apply sumN_ext; intros j Hj; ring. }
    apply sumN_scale_r. }
  repeat match goal with |- _ /\ _ => split end.
  - exact Hscoll.
  - exact Htraj.
  - exact HSAC.
  - exact (Hproj (p4_w C4) s).
  - exact (Hproj (p4_pi C4) s).
  - exact (Hproj (p4_mu C4) s).
  - exact (Hproj (p4_aux C4) s).
Qed.
