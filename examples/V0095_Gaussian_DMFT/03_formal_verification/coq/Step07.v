From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0095_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3),
  (S_collective_pair B_r
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
   S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
     - (1 / 2) * (yD^2 * Hdd + 2 * yD * ytau * Hdt + ytau^2 * Htt) /\
   S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
     - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
              + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
              + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
              + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
              + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
              + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
       - (1 / 2) * (kw^2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
                  + kpi^2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                  + kmu^2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
                  + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                  + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
                  + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
  (forall (Sdim : nat) (inv_sN_k inv_N_k : R) (Phi_k : Mat) (c_k : Vec),
      inv_N_k = inv_sN_k * inv_sN_k ->
      forall s : nat, (s < Sdim)%nat ->
        inv_sN_k * sumN Sdim
          (fun j => Phi_k s j *
             (inv_sN_k * sumN Sdim (fun t => Phi_k t j * c_k t)))
        = sumN Sdim
          (fun t => gram_from_Phi Sdim inv_N_k Phi_k s t * c_k t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
       yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - intros Sdim invsk invNk Phik ck Hinvk s Hs.
    unfold gram_from_Phi.
    rewrite Hinvk.
    assert (Hfactor :
      sumN Sdim (fun j => Phik s j *
        (invsk * sumN Sdim (fun t => Phik t j * ck t)))
      = invsk * sumN Sdim
          (fun j => Phik s j * sumN Sdim (fun t => Phik t j * ck t))).
    { transitivity
        (sumN Sdim (fun j => invsk *
           (Phik s j * sumN Sdim (fun t => Phik t j * ck t)))).
      - apply sumN_ext; intros j Hj; ring.
      - rewrite sumN_scale_l; reflexivity. }
    rewrite Hfactor.
    replace (invsk *
      (invsk * sumN Sdim
         (fun j => Phik s j * sumN Sdim (fun t => Phik t j * ck t))))
      with ((invsk * invsk) * sumN Sdim
         (fun j => Phik s j * sumN Sdim (fun t => Phik t j * ck t)))
      by ring.
    assert (Hdouble :
      sumN Sdim (fun j => Phik s j *
        sumN Sdim (fun t => Phik t j * ck t))
      = sumN Sdim (fun j =>
          sumN Sdim (fun t => Phik s j * (Phik t j * ck t)))).
    { apply sumN_ext; intros j Hj.
      symmetry. apply sumN_scale_l. }
    rewrite Hdouble.
    rewrite sumN_comm.
    assert (Hinner : forall t : nat,
      sumN Sdim (fun j => Phik s j * (Phik t j * ck t))
      = sumN Sdim (fun j => Phik s j * Phik t j) * ck t).
    { intros t.
      transitivity
        (sumN Sdim (fun j => (Phik s j * Phik t j) * ck t)).
      - apply sumN_ext; intros j Hj; ring.
      - rewrite sumN_scale_r; reflexivity. }
    assert (Hto :
      sumN Sdim (fun t =>
        sumN Sdim (fun j => Phik s j * (Phik t j * ck t)))
      = sumN Sdim (fun t =>
          (sumN Sdim (fun j => Phik s j * Phik t j)) * ck t)).
    { apply sumN_ext; intros t Ht. apply Hinner. }
    rewrite Hto.
    transitivity
      (sumN Sdim (fun t => (invsk * invsk) *
         ((sumN Sdim (fun j => Phik s j * Phik t j)) * ck t))).
    + symmetry. apply sumN_scale_l.
    + apply sumN_ext; intros t Ht; ring.
Qed.
