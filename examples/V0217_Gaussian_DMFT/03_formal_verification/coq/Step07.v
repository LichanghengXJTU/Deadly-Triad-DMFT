From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0217_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec),
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
  = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
  (forall s : nat,
    inv_sN * sumN N (fun j : nat =>
      Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
    =
    sumN Sdim (fun t : nat =>
      gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbn zeta in H16.
  destruct H16 as [Htraj [Hcoll Hac]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hcoll.
  - intros s.
    assert (HfactorL :
      inv_sN * sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t)))
      =
      (inv_sN * inv_sN) * sumN N (fun j : nat =>
        Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))).
    { replace (sumN N (fun j : nat =>
          Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t))))
        with (sumN N (fun j : nat =>
          inv_sN * (Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))))
        by (apply sumN_ext; intros; ring).
      rewrite sumN_scale_l.
      ring. }
    assert (Hinter :
      sumN N (fun j : nat =>
        Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))
      =
      sumN Sdim (fun t : nat =>
        sumN N (fun j : nat => (Phi s j * Phi t j) * c t))).
    { transitivity (sumN N (fun j : nat =>
          sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t)))).
      - apply sumN_ext; intros j Hj.
        rewrite <- sumN_scale_l.
        reflexivity.
      - rewrite sumN_comm.
        apply sumN_ext; intros t Ht.
        apply sumN_ext; intros j Hj.
        ring. }
    assert (Hmat :
      sumN Sdim (fun t : nat =>
        sumN N (fun j : nat => (Phi s j * Phi t j) * c t))
      =
      sumN Sdim (fun t : nat =>
        (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
    { apply sumN_ext; intros t Ht.
      apply sumN_scale_r. }
    assert (Hrhs :
      sumN Sdim (fun t : nat =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t)
      =
      (inv_sN * inv_sN) * sumN Sdim (fun t : nat =>
        (sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
    { unfold gram_from_Phi.
      transitivity (sumN Sdim (fun t : nat =>
        (inv_sN * inv_sN) *
          ((sumN N (fun j : nat => Phi s j * Phi t j)) * c t))).
      - apply sumN_ext; intros t Ht.
        ring.
      - rewrite sumN_scale_l.
        reflexivity. }
    rewrite HfactorL, Hinter, Hmat.
    exact (eq_sym Hrhs).
Qed.
