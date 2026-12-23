From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_kernel_coeff (Sdim : nat) (inv : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv * sumN Sdim (fun t => Phi t j * c t).

Definition step07_kernel_V (N Sdim : nat) (inv : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s => inv * sumN N (fun j => Phi s j * step07_kernel_coeff Sdim inv Phi c j).

Definition step07_kernel_matvec (Sdim : nat) (K : Mat) (c : Vec) : Vec :=
  fun s => sumN Sdim (fun t => K s t * c t).

Theorem v0134_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Phi : Mat) (c : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
      step07_kernel_V N Sdim inv_sN Phi c s =
      step07_kernel_matvec Sdim
        (gram_from_Phi N (inv_sN * inv_sN) Phi) c s).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H.
    cbv zeta in H.
    destruct H as [_ [Hpair _]].
    exact Hpair.
  - intros s.
    unfold step07_kernel_V, step07_kernel_coeff, step07_kernel_matvec, gram_from_Phi.
    assert (Hstep1 :
      sumN N (fun j => Phi s j *
        (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
      = inv_sN * sumN N (fun j => Phi s j *
        sumN Sdim (fun t => Phi t j * c t))).
    { transitivity (sumN N (fun j => inv_sN *
        (Phi s j * sumN Sdim (fun t => Phi t j * c t)))).
      - apply sumN_ext; intros j _; ring.
      - apply sumN_scale_l. }
    rewrite Hstep1.
    replace (inv_sN * (inv_sN *
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))))
      with ((inv_sN * inv_sN) *
        sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))) by ring.
    assert (Hinner :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
      = sumN Sdim (fun t =>
          (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    { transitivity
        (sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
      { apply sumN_ext; intros j _.
        rewrite <- (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c t)).
        reflexivity. }
      rewrite sumN_comm.
      transitivity
        (sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * c t))).
      { apply sumN_ext; intros t _.
        apply sumN_ext; intros j _.
        ring. }
      apply sumN_ext; intros t _.
      apply (sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)). }
    rewrite Hinner.
    rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
      (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)).
    apply sumN_ext; intros t _.
    ring.
Qed.
