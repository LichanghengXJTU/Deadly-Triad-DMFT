From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_kernel_projection :
  forall (N : nat) (inv_sN : R) (Phi : Mat) (c_w : Vec) (s : nat),
    (let w : Vec := fun n => inv_sN * sumN N (fun r => Phi r n * c_w r) in
     let V : Vec := fun q => inv_sN * sumN N (fun n => Phi q n * w n) in
     V s = sumN N (fun r => gram_from_Phi N (inv_sN * inv_sN) Phi s r * c_w r)).
Proof.
  intros N inv_sN Phi c_w s.
  cbv zeta.
  cbn beta.
  unfold gram_from_Phi.
  transitivity ((inv_sN * inv_sN) *
    sumN N (fun n : nat => Phi s n * sumN N (fun r : nat => Phi r n * c_w r))).
  - rewrite <- (sumN_scale_l N inv_sN
      (fun n : nat =>
         Phi s n * (inv_sN * sumN N (fun r : nat => Phi r n * c_w r)))).
    replace (sumN N (fun n : nat =>
        inv_sN * (Phi s n * (inv_sN * sumN N (fun r : nat => Phi r n * c_w r)))))
      with (sumN N (fun n : nat =>
        (inv_sN * inv_sN) *
        (Phi s n * sumN N (fun r : nat => Phi r n * c_w r))))
      by (apply sumN_ext; intros n Hn; ring).
    apply sumN_scale_l.
  - assert (HA :
      sumN N (fun n : nat =>
        Phi s n * sumN N (fun r : nat => Phi r n * c_w r))
      = sumN N (fun r : nat =>
          sumN N (fun n : nat => Phi s n * Phi r n) * c_w r)).
    { transitivity (sumN N (fun n : nat =>
          sumN N (fun r : nat => Phi s n * (Phi r n * c_w r)))).
      - apply sumN_ext. intros n Hn.
        symmetry.
        apply sumN_scale_l.
      - transitivity (sumN N (fun r : nat =>
            sumN N (fun n : nat => Phi s n * (Phi r n * c_w r)))).
        + apply sumN_comm.
        + apply sumN_ext. intros r Hr.
          transitivity
            (sumN N (fun n : nat => (Phi s n * Phi r n) * c_w r)).
          * apply sumN_ext. intros n Hn. ring.
          * apply sumN_scale_r.
    }
    rewrite HA.
    rewrite <- (sumN_scale_l N (inv_sN * inv_sN)
      (fun r : nat =>
         sumN N (fun n : nat => Phi s n * Phi r n) * c_w r)).
    apply sumN_ext. intros r Hr. ring.
Qed.

Theorem v0135_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_w : Vec) (s : nat),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD^2 * Hdd + 2 * yD * ytau * Hdt + ytau^2 * Htt)
    /\ S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
              + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
              + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) * (kw^2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) + kpi^2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                 + kmu^2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                 + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))
    /\ (let w : Vec := fun n => inv_sN * sumN N (fun r => Phi r n * c_w r) in
        let V : Vec := fun q => inv_sN * sumN N (fun n => Phi q n * w n) in
        V s = sumN N (fun r => gram_from_Phi N (inv_sN * inv_sN) Phi s r * c_w r)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_w s.
  pose proof
    (@eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat)
    as H16.
  cbv zeta in H16.
  destruct H16 as [H_traj [H_pair H_AC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact H_traj.
  - exact H_pair.
  - exact H_AC.
  - exact (Step07_kernel_projection N inv_sN Phi c_w s).
Qed.
