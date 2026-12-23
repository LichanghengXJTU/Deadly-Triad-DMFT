From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0208_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3) (Phi : Mat) (cv : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\
    (forall s : nat,
      inv_sN * sumN N
        (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cv t)))
      = sumN Sdim
        (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cv t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi cv.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction N M KB
        B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H.
    cbv zeta in H.
    destruct H as [_ [Hpair _]].
    exact Hpair.
  - intros s.
    unfold gram_from_Phi.
    assert (Hsum1 :
      sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cv t)))
      = sumN N (fun j => inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * cv t))))
      by (apply sumN_ext; intros j _; ring).
    rewrite Hsum1.
    rewrite sumN_scale_l.
    replace (inv_sN *
      (inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cv t))))
      with ((inv_sN * inv_sN) *
        sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cv t))) by ring.
    assert (Hsum2 :
      sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cv t))
      = sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * cv t))))
      by (apply sumN_ext; intros j _; symmetry; apply sumN_scale_l).
    rewrite Hsum2.
    rewrite sumN_comm.
    assert (Hsum3 :
      sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * cv t)))
      = sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * cv t)))
      by (apply sumN_ext; intros t _; apply sumN_ext; intros j _; ring).
    rewrite Hsum3.
    assert (Hsum4 :
      sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * cv t))
      = sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * cv t))
      by (apply sumN_ext; intros t _; apply sumN_scale_r).
    rewrite Hsum4.
    assert (Hsum5 :
      sumN Sdim
        (fun t => (inv_sN * inv_sN * sumN N (fun j => Phi s j * Phi t j)) * cv t)
      = sumN Sdim
        (fun t => (inv_sN * inv_sN) *
          ((sumN N (fun j => Phi s j * Phi t j)) * cv t)))
      by (apply sumN_ext; intros t _; ring).
    rewrite Hsum5.
    rewrite sumN_scale_l.
    ring.
Qed.
