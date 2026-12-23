From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0185_step07_causal_saddle_reduction :
  forall (N M Ns : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_w : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
      sumN Ns (fun r : nat =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s r * c_w r) =
      inv_sN * sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN Ns (fun r : nat => Phi r j * c_w r)))).
Proof.
  intros N M Ns KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_w.
  repeat match goal with |- _ /\ _ => split end.
  - exact (proj1 (proj2
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat))).
  - intro s.
    unfold gram_from_Phi.
    assert (Hleft :
      sumN Ns (fun r : nat =>
        inv_sN * inv_sN * sumN N (fun j : nat => Phi s j * Phi r j) * c_w r)
      = (inv_sN * inv_sN) *
        sumN N (fun j : nat =>
          Phi s j * sumN Ns (fun r : nat => Phi r j * c_w r))).
    {
      transitivity ((inv_sN * inv_sN) *
        sumN Ns (fun r : nat =>
          sumN N (fun j : nat => Phi s j * Phi r j) * c_w r)).
      {
        rewrite <- sumN_scale_l.
        apply sumN_ext.
        intros r Hr.
        ring.
      }
      transitivity ((inv_sN * inv_sN) *
        sumN Ns (fun r : nat =>
          sumN N (fun j : nat => Phi s j * Phi r j * c_w r))).
      {
        apply (f_equal (fun x : R => (inv_sN * inv_sN) * x)).
        apply sumN_ext.
        intros r Hr.
        rewrite <- sumN_scale_r.
        reflexivity.
      }
      transitivity ((inv_sN * inv_sN) *
        sumN N (fun j : nat =>
          sumN Ns (fun r : nat => Phi s j * Phi r j * c_w r))).
      {
        apply (f_equal (fun x : R => (inv_sN * inv_sN) * x)).
        apply (sumN_comm Ns N (fun r j => Phi s j * Phi r j * c_w r)).
      }
      apply (f_equal (fun x : R => (inv_sN * inv_sN) * x)).
      apply sumN_ext.
      intros j Hj.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros r Hr.
      ring.
    }
    rewrite Hleft.
    assert (Hrhs :
      sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN Ns (fun r : nat => Phi r j * c_w r))) =
      inv_sN * sumN N (fun j : nat =>
        Phi s j * sumN Ns (fun r : nat => Phi r j * c_w r))).
    {
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros j Hj.
      ring.
    }
    rewrite Hrhs.
    ring.
Qed.
