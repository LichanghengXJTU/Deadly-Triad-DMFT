From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_projection :
  forall (Sdim N : nat) (invN : R) (Phi : Mat) (c : nat -> R) (s0 : nat),
    invN * dot N (fun j : nat => Phi s0 j)
      (fun j : nat => invN * sumN Sdim (fun t : nat => Phi t j * c t))
    = sumN Sdim
        (fun t : nat => gram_from_Phi N (invN * invN) Phi s0 t * c t).
Proof.
  intros Sdim N invN Phi c s0.
  unfold dot, gram_from_Phi.
  assert (Hinner : forall j : nat,
    Phi s0 j * (invN * sumN Sdim (fun t : nat => Phi t j * c t)) =
    invN * sumN Sdim (fun t : nat => Phi s0 j * (Phi t j * c t))).
  { intros j.
    rewrite (sumN_scale_l Sdim (Phi s0 j) (fun t : nat => Phi t j * c t)).
    ring. }
  replace (sumN N
    (fun j : nat => Phi s0 j * (invN * sumN Sdim (fun t : nat => Phi t j * c t))))
    with (sumN N
      (fun j : nat => invN * sumN Sdim (fun t : nat => Phi s0 j * (Phi t j * c t))))
    by (apply sumN_ext; intros j Hj; symmetry; exact (Hinner j)).
  rewrite sumN_scale_l.
  set (X := sumN N
    (fun j : nat => sumN Sdim (fun t : nat => Phi s0 j * (Phi t j * c t)))).
  replace (invN * (invN * X)) with ((invN * invN) * X) by ring.
  unfold X.
  rewrite sumN_comm.
  rewrite <- (sumN_scale_l Sdim (invN * invN)
    (fun t : nat => sumN N (fun j : nat => Phi s0 j * (Phi t j * c t)))).
  apply sumN_ext.
  intros t Ht.
  replace (sumN N (fun j : nat => Phi s0 j * (Phi t j * c t)))
    with (sumN N (fun j : nat => (Phi s0 j * Phi t j) * c t))
    by (apply sumN_ext; intros j Hj; ring).
  rewrite sumN_scale_r.
  ring.
Qed.

Theorem v0112_step07_causal_saddle_reduction :
  forall (Sdim N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat)
    (c_w c_pi c_eta : nat -> R) (onesS : nat -> R),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
    = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat, (s < Sdim)%nat ->
      inv_sN * dot N (fun j : nat => Phi s j)
        (fun j : nat => inv_sN * sumN Sdim (fun t : nat => Phi t j * c_w t))
      = sumN Sdim
          (fun t : nat => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t)) /\
    (forall s : nat, (s < Sdim)%nat ->
      inv_sM * dot M (fun j : nat => Psi s j)
        (fun j : nat => inv_sM * sumN Sdim (fun t : nat => Psi t j * c_pi t))
      = sumN Sdim
          (fun t : nat => gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_pi t)) /\
    (forall s : nat, (s < Sdim)%nat ->
      onesS s +
      inv_sM * dot M (fun j : nat => Psi s j)
        (fun j : nat => inv_sM * sumN Sdim (fun t : nat => Psi t j * c_eta t))
      = onesS s +
        sumN Sdim
          (fun t : nat => gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_eta t)).
Proof.
  intros Sdim N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi Psi c_w c_pi c_eta onesS.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  simpl in H16.
  destruct H16 as [Htraj [Hpair _]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hpair.
  - intros s Hs.
    exact (step07_kernel_projection Sdim N inv_sN Phi c_w s).
  - intros s Hs.
    exact (step07_kernel_projection Sdim M inv_sM Psi c_pi s).
  - intros s Hs.
    rewrite (step07_kernel_projection Sdim M inv_sM Psi c_eta s).
    reflexivity.
Qed.
