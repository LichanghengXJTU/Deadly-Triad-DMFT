From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0037_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cvec : Vec) (s : nat),
    sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cvec t) =
      (inv_sN * inv_sN) *
        sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t))
    /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0.
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi cvec s.
  split.
  - unfold gram_from_Phi.
    transitivity
      (sumN Sdim (fun t => (inv_sN * inv_sN) *
        (sumN N (fun j => Phi s j * Phi t j) * cvec t))).
    + apply sumN_ext; intros t Ht; ring.
    + rewrite sumN_scale_l.
      assert (Hinner :
        sumN Sdim (fun t => sumN N (fun j => Phi s j * Phi t j) * cvec t) =
        sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t))).
      { transitivity
          (sumN Sdim (fun t => sumN N (fun j => (Phi s j * Phi t j) * cvec t))).
        - apply sumN_ext; intros t Ht.
          symmetry. apply sumN_scale_r.
        - rewrite (sumN_comm Sdim N (fun t j => (Phi s j * Phi t j) * cvec t)).
          apply sumN_ext; intros j Hj.
          transitivity (sumN Sdim (fun t => Phi s j * (Phi t j * cvec t))).
          + apply sumN_ext; intros t Ht; ring.
          + rewrite sumN_scale_l; reflexivity. }
      rewrite Hinner; reflexivity.
  - exact (proj1 (proj2
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat))).
Qed.
