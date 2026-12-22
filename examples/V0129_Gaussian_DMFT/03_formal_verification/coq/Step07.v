From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0129_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (coef : nat -> R),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
       inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * coef t)))
       = sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * coef t)).
Proof.
  intros N M S KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi coef.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq.
    cbv zeta in Heq.
    destruct Heq as [Htraj [Hpair HAC]].
    exact Hpair.
  - intros s.
    unfold gram_from_Phi.
    assert (Hlhs_ext :
      sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * coef t)))
      = sumN N (fun j => inv_sN * (Phi s j * sumN S (fun t => Phi t j * coef t)))).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite Hlhs_ext.
    rewrite sumN_scale_l.
    replace (inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * coef t))))
      with ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * coef t)))
      by ring.
    assert (Hrhs_ext :
      sumN S (fun t => inv_sN * inv_sN * sumN N (fun j => Phi s j * Phi t j) * coef t)
      = sumN S (fun t => (inv_sN * inv_sN) * ((sumN N (fun j => Phi s j * Phi t j)) * coef t))).
    { apply sumN_ext; intros t Ht; ring. }
    rewrite Hrhs_ext.
    rewrite sumN_scale_l.
    assert (Hsum :
      sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * coef t))
      = sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * coef t)).
    { transitivity
        (sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * coef t)))).
      - apply sumN_ext; intros j Hj.
        symmetry.
        apply sumN_scale_l.
      - rewrite sumN_comm.
        apply sumN_ext; intros t Ht.
        transitivity (sumN N (fun j => (Phi s j * Phi t j) * coef t)).
        + apply sumN_ext; intros j Hj; ring.
        + apply sumN_scale_r. }
    rewrite Hsum.
    reflexivity.
Qed.
