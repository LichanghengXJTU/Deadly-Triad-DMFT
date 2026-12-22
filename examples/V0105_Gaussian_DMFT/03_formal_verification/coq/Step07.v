From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_w_vec (N Ns : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) : Vec :=
  fun j => inv_sN * sumN Ns (fun t => Phi t j * cw t).

Definition step07_V_w (N Ns : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) : Vec :=
  fun s => inv_sN * sumN N (fun j => Phi s j * step07_w_vec N Ns inv_sN Phi cw j).

Definition step07_mat_vec (Ns : nat) (K : Mat) (c : Vec) : Vec :=
  fun s => sumN Ns (fun t => K s t * c t).

Lemma step07_kernel_span_projection :
  forall (N Ns : nat) (inv_sN : R) (Phi : Mat) (cw : Vec) (s : nat),
    step07_V_w N Ns inv_sN Phi cw s =
    step07_mat_vec Ns (gram_from_Phi N (inv_sN * inv_sN) Phi) cw s.
Proof.
  intros N Ns inv_sN Phi cw s.
  unfold step07_V_w, step07_w_vec, step07_mat_vec, gram_from_Phi.
  assert (Hsum :
    sumN N (fun j => Phi s j * (inv_sN * sumN Ns (fun t => Phi t j * cw t)))
    = inv_sN * sumN N (fun j => Phi s j * sumN Ns (fun t => Phi t j * cw t))).
  { rewrite <- (sumN_scale_l N inv_sN
                   (fun j => Phi s j * sumN Ns (fun t => Phi t j * cw t))).
    apply sumN_ext. intros j Hj. ring. }
  rewrite Hsum.
  replace (inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN Ns (fun t => Phi t j * cw t))))
    with ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN Ns (fun t => Phi t j * cw t)))
    by ring.
  assert (H1 :
    sumN N (fun j => Phi s j * sumN Ns (fun t => Phi t j * cw t))
    = sumN N (fun j => sumN Ns (fun t => Phi s j * (Phi t j * cw t)))).
  { apply sumN_ext. intros j Hj.
    symmetry. apply sumN_scale_l. }
  assert (Hcomm :
    sumN N (fun j => Phi s j * sumN Ns (fun t => Phi t j * cw t))
    = sumN Ns (fun t => sumN N (fun j => Phi s j * (Phi t j * cw t)))).
  { rewrite H1. apply sumN_comm. }
  rewrite Hcomm.
  rewrite <- (sumN_scale_l Ns (inv_sN * inv_sN)
                 (fun t => sumN N (fun j => Phi s j * (Phi t j * cw t)))).
  apply sumN_ext. intros t Ht.
  assert (Hinner :
    sumN N (fun j => Phi s j * (Phi t j * cw t))
    = sumN N (fun j => Phi s j * Phi t j) * cw t).
  { transitivity (sumN N (fun j => (Phi s j * Phi t j) * cw t)).
    - apply sumN_ext. intros j Hj. ring.
    - apply sumN_scale_r. }
  rewrite Hinner. ring.
Qed.

Theorem v0105_step07_causal_saddle_reduction :
  forall (N M Ns : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Phi : Mat) (cw_vec : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
      step07_V_w N Ns inv_sN Phi cw_vec s =
      step07_mat_vec Ns (gram_from_Phi N (inv_sN * inv_sN) Phi) cw_vec s).
Proof.
  intros N M Ns KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi cw_vec.
  split.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    simpl in H16.
    destruct H16 as [_ [Hcoll _]].
    exact Hcoll.
  - intros s.
    apply step07_kernel_span_projection.
Qed.
