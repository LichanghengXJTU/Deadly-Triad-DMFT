From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_kernel_projection :
  forall (Sdim Ndim : nat) (Phi : Mat) (c : Vec) (a invN : R),
    a * a = invN ->
    forall s : nat, (s < Sdim)%nat ->
      a * sumN Ndim (fun j => Phi s j * (a * sumN Sdim (fun t => Phi t j * c t)))
      = sumN Sdim (fun t => gram_from_Phi Ndim invN Phi s t * c t).
Proof.
  intros Sdim Ndim Phi c a invN Ha s Hs.
  unfold gram_from_Phi.
  assert (Hinner :
    sumN Ndim (fun j => Phi s j * (a * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Ndim (fun j => a * (Phi s j * sumN Sdim (fun t => Phi t j * c t)))).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite Hinner.
  rewrite sumN_scale_l.
  assert (Haa :
    a * (a * sumN Ndim (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)))
    = invN * sumN Ndim (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
  { rewrite <- Ha; ring. }
  rewrite Haa.
  assert (Hsplit :
    sumN Ndim (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
    = sumN Ndim (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext; intros j Hj. rewrite <- sumN_scale_l. reflexivity. }
  assert (Hswap :
    sumN Ndim (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))
    = sumN Sdim (fun t => sumN Ndim (fun j => Phi s j * (Phi t j * c t)))).
  { exact (sumN_comm Ndim Sdim (fun j t => Phi s j * (Phi t j * c t))). }
  assert (Hfactor :
    sumN Sdim (fun t => sumN Ndim (fun j => Phi s j * (Phi t j * c t)))
    = sumN Sdim (fun t => (sumN Ndim (fun j => Phi s j * Phi t j)) * c t)).
  { apply sumN_ext; intros t Ht.
    rewrite <- (sumN_scale_r Ndim (c t) (fun j => Phi s j * Phi t j)).
    apply sumN_ext; intros j Hj; ring. }
  rewrite Hsplit, Hswap, Hfactor.
  rewrite <- (sumN_scale_l Sdim invN
    (fun t => (sumN Ndim (fun j => Phi s j * Phi t j)) * c t)).
  apply sumN_ext; intros t Ht; ring.
Qed.

Theorem v0039_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (aPhi invPhi : R) (Phi : Mat) (c_w : Vec)
    (aPsi invPsi : R) (Psi : Mat) (c_pi c_eta : Vec),
    aPhi * aPhi = invPhi ->
    aPsi * aPsi = invPsi ->
    and (S_collective_pair B_r
           (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
           (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0)
        (and (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
               (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
               (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
             = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt))
             (and (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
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
                               + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
                  (and (forall s : nat, (s < Sdim)%nat ->
                         aPhi * sumN N (fun j => Phi s j * (aPhi * sumN Sdim (fun t => Phi t j * c_w t)))
                         = sumN Sdim (fun t => gram_from_Phi N invPhi Phi s t * c_w t))
                       (and (forall s : nat, (s < Sdim)%nat ->
                              aPsi * sumN M (fun j => Psi s j * (aPsi * sumN Sdim (fun t => Psi t j * c_pi t)))
                              = sumN Sdim (fun t => gram_from_Phi M invPsi Psi s t * c_pi t))
                            (forall s : nat, (s < Sdim)%nat ->
                              1 + aPsi * sumN M (fun j => Psi s j * (aPsi * sumN Sdim (fun t => Psi t j * c_eta t)))
                              = 1 + sumN Sdim (fun t => gram_from_Phi M invPsi Psi s t * c_eta t)))))).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         aPhi invPhi Phi c_w aPsi invPsi Psi c_pi c_eta
         HaPhi HaPsi.
  destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as [Htraj [Hpair HAC]].
  repeat match goal with |- and _ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - exact HAC.
  - exact (Step07_kernel_projection Sdim N Phi c_w aPhi invPhi HaPhi).
  - exact (Step07_kernel_projection Sdim M Psi c_pi aPsi invPsi HaPsi).
  - intros s Hs.
    exact (f_equal (fun z : R => 1 + z)
      (Step07_kernel_projection Sdim M Psi c_eta aPsi invPsi HaPsi s Hs)).
Qed.
