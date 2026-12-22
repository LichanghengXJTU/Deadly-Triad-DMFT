From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_projection :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (coef : Vec) (s : nat),
    inv_sN * sumN N
      (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * coef t)))
    = sumN Sdim
      (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * coef t).
Proof.
  intros N Sdim inv_sN Phi coef s.
  unfold gram_from_Phi.
  assert (H1 :
    sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * coef t)))
    = sumN N (fun j => inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * coef t)))).
  { apply sumN_ext; intros j Hj.
    ring. }
  rewrite H1.
  rewrite sumN_scale_l.
  replace (inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * coef t))))
    with ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * coef t))) by ring.
  assert (H2 :
    sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * coef t))
    = sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * coef t)))).
  { apply sumN_ext; intros j Hj.
    rewrite sumN_scale_l.
    ring. }
  rewrite H2.
  rewrite sumN_comm.
  assert (H3a :
    sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * coef t)))
    = sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * coef t))).
  { apply sumN_ext; intros t Ht.
    apply sumN_ext; intros j Hj.
    ring. }
  rewrite H3a.
  assert (H3b :
    sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * coef t))
    = sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * coef t)).
  { apply sumN_ext; intros t Ht.
    rewrite sumN_scale_r.
    reflexivity. }
  rewrite H3b.
  rewrite <- sumN_scale_l.
  apply sumN_ext; intros t Ht.
  ring.
Qed.

Theorem v0077_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3) (Phi Psi : Mat) (coef_w coef_pi : Vec),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
    let Kphi := gram_from_Phi N (inv_sN * inv_sN) Phi in
    let Kpsi := gram_from_Phi M (inv_sM * inv_sM) Psi in
    S_collective_pair B_r OP0 L0 = 0 /\
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    (forall s : nat,
       inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * coef_w t))) =
       sumN Sdim (fun t => Kphi s t * coef_w t)) /\
    (forall s : nat,
       inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * coef_pi t))) =
       sumN Sdim (fun t => Kpsi s t * coef_pi t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
         w_R X Xhat Phi Psi coef_w coef_pi.
  cbn zeta.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
    w_R X Xhat) as H16.
  cbn zeta in H16.
  destruct H16 as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - intros s. apply step07_kernel_projection.
  - intros s. apply step07_kernel_projection.
Qed.
