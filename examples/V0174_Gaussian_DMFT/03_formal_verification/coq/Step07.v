From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0174_step07_causal_saddle_reduction :
  forall (S N M : nat) (KB : KernelBlocks) (Phi : Mat) (cvec : Vec)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3),
    (forall s : nat,
      inv_sN * dot N (fun j : nat => Phi s j)
        (fun j : nat => inv_sN * sumN S (fun t : nat => Phi t j * cvec t))
      = sumN S (fun t : nat =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s t * cvec t))
    /\ S_collective_pair B_r
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
       = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt).
Proof.
  intros S N M KB Phi cvec B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat.
  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
       yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hcoll _]].
  repeat match goal with |- _ /\ _ => split end.
  - intros s.
    unfold dot, gram_from_Phi.
    assert (H1 : forall j : nat, (j < N)%nat ->
      Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * cvec t))
      = inv_sN * (Phi s j * sumN S (fun t : nat => Phi t j * cvec t))).
    { intros j Hj; ring. }
    rewrite (sumN_ext N
      (fun j : nat => Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * cvec t)))
      (fun j : nat => inv_sN * (Phi s j * sumN S (fun t : nat => Phi t j * cvec t)))
      H1).
    rewrite sumN_scale_l.
    replace (inv_sN * (inv_sN * sumN N
        (fun j : nat => Phi s j * sumN S (fun t : nat => Phi t j * cvec t))))
      with ((inv_sN * inv_sN) * sumN N
        (fun j : nat => Phi s j * sumN S (fun t : nat => Phi t j * cvec t)))
      by ring.
    assert (Hp : sumN N
        (fun j : nat => Phi s j * sumN S (fun t : nat => Phi t j * cvec t))
      = sumN S (fun t : nat =>
          (sumN N (fun j : nat => Phi s j * Phi t j)) * cvec t)).
    { transitivity
        (sumN N (fun j : nat =>
          sumN S (fun t : nat => Phi s j * (Phi t j * cvec t)))).
      - apply sumN_ext; intros j Hj.
        symmetry.
        apply sumN_scale_l.
      - rewrite sumN_comm.
        apply sumN_ext; intros t Ht.
        transitivity
          (sumN N (fun j : nat => (Phi s j * Phi t j) * cvec t)).
        + apply sumN_ext; intros j Hj; ring.
        + apply sumN_scale_r.
    }
    rewrite Hp.
    rewrite <- sumN_scale_l.
    apply sumN_ext; intros t Ht; ring.
  - exact Hcoll.
  - exact Htraj.
Qed.
