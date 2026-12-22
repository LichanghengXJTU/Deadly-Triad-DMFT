From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0016_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (s : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    inv_sN * sumN N (fun j : nat => Phi s j *
       (inv_sN * sumN S (fun t : nat => Phi t j * c t)))
     = sumN S (fun t : nat =>
         gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).
Proof.
  intros.
  split.
  - exact (proj1 (proj2
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau
        Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat))).
  - unfold gram_from_Phi.
    replace (sumN S (fun t : nat =>
        ((inv_sN * inv_sN) * sumN N (fun j : nat => Phi s j * Phi t j)) * c t))
      with (sumN S (fun t : nat =>
        (inv_sN * inv_sN) * (sumN N (fun j : nat => Phi s j * Phi t j) * c t)))
      by (apply sumN_ext; intros t Ht; ring).
    rewrite (sumN_scale_l S (inv_sN * inv_sN)
      (fun t : nat => sumN N (fun j : nat => Phi s j * Phi t j) * c t)).
    replace (sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c t))))
      with (sumN N (fun j : nat =>
        inv_sN * (Phi s j * sumN S (fun t : nat => Phi t j * c t))))
      by (apply sumN_ext; intros j Hj; ring).
    rewrite (sumN_scale_l N inv_sN
      (fun j : nat => Phi s j * sumN S (fun t : nat => Phi t j * c t))).
    replace (inv_sN * (inv_sN * sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t))))
      with ((inv_sN * inv_sN) * sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t)))
      by ring.
    replace (sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t)))
      with (sumN N (fun j : nat =>
        sumN S (fun t : nat => Phi s j * (Phi t j * c t))))
      by (apply sumN_ext; intros j Hj;
          rewrite <- (sumN_scale_l S (Phi s j) (fun t : nat => Phi t j * c t));
          reflexivity).
    rewrite sumN_comm.
    apply (f_equal (fun x => (inv_sN * inv_sN) * x)).
    apply sumN_ext; intros t Ht.
    rewrite <- (sumN_scale_r N (c t) (fun j : nat => Phi s j * Phi t j)).
    apply sumN_ext; intros j Hj; ring.
Qed.
