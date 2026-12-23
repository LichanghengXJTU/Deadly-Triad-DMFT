From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_gram_projection :
  forall (N Sdim : nat) (invN : R) (Phi : Mat) (c : Vec) (s : nat),
    (s < Sdim)%nat ->
    invN * sumN N (fun j => Phi s j * (invN * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Sdim (fun t => gram_from_Phi N (invN * invN) Phi s t * c t).
Proof.
  intros N Sdim invN Phi c s _Hs.
  unfold gram_from_Phi.
  assert (HL : invN * sumN N (fun j => Phi s j * (invN * sumN Sdim (fun t => Phi t j * c t)))
             = (invN * invN) * sumN N (fun j => sumN Sdim (fun t => Phi s j * Phi t j * c t))).
  {
    assert (Hinner : sumN N (fun j => Phi s j * (invN * sumN Sdim (fun t => Phi t j * c t)))
                   = invN * sumN N (fun j => sumN Sdim (fun t => Phi s j * Phi t j * c t))).
    {
      rewrite <- (sumN_scale_l N invN (fun j => sumN Sdim (fun t => Phi s j * Phi t j * c t))).
      apply sumN_ext; intros j _Hj.
      assert (Heq : sumN Sdim (fun t => Phi s j * Phi t j * c t)
                  = Phi s j * sumN Sdim (fun t => Phi t j * c t)).
      {
        rewrite <- (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c t)).
        apply sumN_ext; intros t _Ht; ring.
      }
      rewrite Heq. ring.
    }
    rewrite Hinner. ring.
  }
  rewrite HL.
  assert (Hcomm : sumN N (fun j => sumN Sdim (fun t => Phi s j * Phi t j * c t))
                 = sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j * c t))).
  { exact (sumN_comm N Sdim (fun j t => Phi s j * Phi t j * c t)). }
  rewrite Hcomm.
  rewrite <- (sumN_scale_l Sdim (invN * invN)
              (fun t => sumN N (fun j => Phi s j * Phi t j * c t))).
  apply sumN_ext; intros t _Ht.
  rewrite (sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)).
  ring.
Qed.

Theorem v0146_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (cwS cpiS cmuS cetaS : Vec),
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
    = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
  S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
             + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
             + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
                 + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                 + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
                 + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                 + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
                 + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
  (forall s, (s < Sdim)%nat ->
     inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cwS t)))
     = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cwS t)) /\
  (forall s, (s < Sdim)%nat ->
     inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cpiS t)))
     = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpiS t)) /\
  (forall s, (s < Sdim)%nat ->
     inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cmuS t)))
     = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cmuS t)) /\
  (forall s, (s < Sdim)%nat ->
     inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cetaS t)))
     = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cetaS t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Phi Psi cwS cpiS cmuS cetaS.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
                N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
                Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
                LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact (proj1 H16).
  - exact (proj1 (proj2 H16)).
  - exact (proj2 (proj2 H16)).
  - intros s Hs. apply step07_gram_projection. exact Hs.
  - intros s Hs. apply step07_gram_projection. exact Hs.
  - intros s Hs. apply step07_gram_projection. exact Hs.
  - intros s Hs. apply step07_gram_projection. exact Hs.
Qed.
