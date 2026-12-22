From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0010_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r invN invM gamma kw kpi kmu cwGA cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (S : nat) (inv_sN : R) (Phi : Mat) (cwK : Vec) (s : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * cwK t)))
      = sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cwK t).
Proof.
  intros N M KB B_r invN invM gamma kw kpi kmu cwGA cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat S inv_sN Phi cwK s.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r invN invM gamma kw kpi kmu cwGA cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    simpl in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - unfold gram_from_Phi.
    assert (H1 :
      sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * cwK t)))
      = sumN N (fun j => inv_sN * (Phi s j * sumN S (fun t => Phi t j * cwK t)))).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite H1.
    rewrite (sumN_scale_l N inv_sN
      (fun j => Phi s j * sumN S (fun t => Phi t j * cwK t))).
    replace (inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * cwK t))))
      with ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * cwK t))) by ring.
    assert (H2 :
      sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * cwK t))
      = sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * cwK t)))).
    { apply sumN_ext. intros j Hj. symmetry.
      apply (sumN_scale_l S (Phi s j) (fun t => Phi t j * cwK t)). }
    rewrite H2.
    rewrite (sumN_comm N S (fun j t => Phi s j * (Phi t j * cwK t))).
    assert (Hscale :
      (inv_sN * inv_sN) * sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * cwK t)))
      = sumN S (fun t => (inv_sN * inv_sN) * sumN N (fun j => Phi s j * (Phi t j * cwK t)))).
    { symmetry.
      apply (sumN_scale_l S (inv_sN * inv_sN)
        (fun t => sumN N (fun j => Phi s j * (Phi t j * cwK t)))). }
    rewrite Hscale.
    apply sumN_ext. intros t Ht.
    assert (HtN :
      sumN N (fun j => Phi s j * (Phi t j * cwK t))
      = sumN N (fun j => (Phi s j * Phi t j) * cwK t)).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite HtN.
    rewrite (sumN_scale_r N (cwK t) (fun j => Phi s j * Phi t j)).
    ring.
Qed.
