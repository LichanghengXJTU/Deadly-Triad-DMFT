From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0076_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Sdim : nat) (Phi : Mat) (c : Vec) (inv_sK : R) (s : nat),
  (forall (n : nat) (Bcoef : R)
      (vLH vLU vLQ vH vh vU vu vQ vF : Vec),
      sumN n (fun i =>
          (Bcoef / 2) * vLH i * (vH i - vh i)
        + Bcoef * vLU i * (vU i - vu i)
        + (Bcoef / 2) * vLQ i * (vQ i - vF i))
      = (Bcoef / 2) * sumN n (fun i => vLH i * (vH i - vh i))
        + Bcoef * sumN n (fun i => vLU i * (vU i - vu i))
        + (Bcoef / 2) * sumN n (fun i => vLQ i * (vQ i - vF i)))
  /\ S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
  /\ S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
  /\ S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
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
  /\ sumN Sdim (fun t => gram_from_Phi N inv_sK Phi s t * c t)
      = inv_sK * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Sdim Phi c inv_sK s.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - intros n Bcoef vLH vLU vLQ vH vh vU vu vQ vF.
    rewrite sumN_plus.
    rewrite sumN_plus.
    assert (H1 :
      sumN n (fun i => (Bcoef / 2) * vLH i * (vH i - vh i))
      = (Bcoef / 2) * sumN n (fun i => vLH i * (vH i - vh i))).
    { rewrite <- (sumN_scale_l n (Bcoef / 2)
                    (fun i => vLH i * (vH i - vh i))).
      apply sumN_ext; intros i Hi.
      field; repeat split; try lra; try nra. }
    assert (H2 :
      sumN n (fun i => Bcoef * vLU i * (vU i - vu i))
      = Bcoef * sumN n (fun i => vLU i * (vU i - vu i))).
    { rewrite <- (sumN_scale_l n Bcoef
                    (fun i => vLU i * (vU i - vu i))).
      apply sumN_ext; intros i Hi; ring. }
    assert (H3 :
      sumN n (fun i => (Bcoef / 2) * vLQ i * (vQ i - vF i))
      = (Bcoef / 2) * sumN n (fun i => vLQ i * (vQ i - vF i))).
    { rewrite <- (sumN_scale_l n (Bcoef / 2)
                    (fun i => vLQ i * (vQ i - vF i))).
      apply sumN_ext; intros i Hi.
      field; repeat split; try lra; try nra. }
    rewrite H1, H2, H3.
    reflexivity.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - unfold gram_from_Phi.
    assert (Hscale :
      sumN Sdim (fun t => (inv_sK * sumN N (fun j => Phi s j * Phi t j)) * c t)
      = inv_sK * sumN Sdim
          (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    { rewrite <- (sumN_scale_l Sdim inv_sK
                    (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
      apply sumN_ext; intros t Ht; ring. }
    rewrite Hscale.
    assert (Hinner :
      sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)
      = sumN Sdim (fun t => sumN N
          (fun j => (Phi s j * Phi t j) * c t))).
    { apply sumN_ext; intros t Ht.
      rewrite <- (sumN_scale_r N (c t)
                    (fun j => Phi s j * Phi t j)).
      apply sumN_ext; intros j Hj; ring. }
    rewrite Hinner.
    rewrite (sumN_comm Sdim N
               (fun t j => (Phi s j * Phi t j) * c t)).
    apply f_equal.
    apply sumN_ext; intros j Hj.
    rewrite <- (sumN_scale_l Sdim (Phi s j)
                    (fun t => Phi t j * c t)).
    apply sumN_ext; intros t Ht; ring.
Qed.
