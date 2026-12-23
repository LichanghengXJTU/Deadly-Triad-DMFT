From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_span_projection :
  forall (N S : nat) (inv_sN inv_N : R) (Phi : Mat) (c : Vec),
    inv_sN * inv_sN = inv_N ->
    forall s : nat,
      inv_sN * sumN N (fun j => (inv_sN * sumN S (fun t => Phi t j * c t)) * Phi s j)
      = sumN S (fun t => gram_from_Phi N inv_N Phi s t * c t).
Proof.
  intros N S inv_sN inv_N Phi c Hsq s.
  unfold gram_from_Phi.
  replace (sumN N (fun j => (inv_sN * sumN S (fun t => Phi t j * c t)) * Phi s j))
    with (sumN N (fun j => inv_sN * ((sumN S (fun t => Phi t j * c t)) * Phi s j)))
    by (apply sumN_ext; intros j Hj; ring).
  rewrite sumN_scale_l.
  replace (inv_sN * (inv_sN * sumN N (fun j => (sumN S (fun t => Phi t j * c t)) * Phi s j)))
    with ((inv_sN * inv_sN) * sumN N (fun j => (sumN S (fun t => Phi t j * c t)) * Phi s j))
    by ring.
  rewrite Hsq.
  replace (sumN N (fun j => (sumN S (fun t => Phi t j * c t)) * Phi s j))
    with (sumN N (fun j => sumN S (fun t => (Phi t j * c t) * Phi s j)))
    by (apply sumN_ext; intros j Hj; rewrite <- sumN_scale_r; reflexivity).
  rewrite sumN_comm.
  rewrite <- sumN_scale_l.
  apply sumN_ext.
  intros t Ht.
  replace (sumN N (fun j => (Phi t j * c t) * Phi s j))
    with (sumN N (fun j => (Phi s j * Phi t j) * c t))
    by (apply sumN_ext; intros j Hj; ring).
  rewrite sumN_scale_r.
  ring.
Qed.

Theorem v0184_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM inv_N gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3) (Phi : Mat) (c_w : Vec),
    inv_sN * inv_sN = inv_N ->
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
      inv_sN * sumN N (fun j => (inv_sN * sumN S (fun t => Phi t j * c_w t)) * Phi s j)
      = sumN S (fun t => gram_from_Phi N inv_N Phi s t * c_w t)).
Proof.
  intros N M S KB B_r inv_sN inv_sM inv_N gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_w Hsq.
  repeat match goal with |- _ /\ _ => split end.
  - exact (proj1 (proj2
                (eq16_causal_saddle_traj_and_susceptibility_reduction
                   N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
                   yD ytau Fw Fpi Fmu
                   Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
                   LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat))).
  - intros s.
    exact (step07_kernel_span_projection N S inv_sN inv_N Phi c_w Hsq s).
Qed.
