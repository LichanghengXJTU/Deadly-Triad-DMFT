From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_kernel_span_projection :
  forall (Nfeat Sdim : nat) (Phi : Mat) (c : Vec)
         (inv_feat : R) (s : nat),
    inv_feat * sumN Nfeat (fun j => Phi s j *
      (inv_feat * sumN Sdim (fun t => Phi t j * c t)))
    = sumN Sdim (fun t =>
        gram_from_Phi Nfeat (inv_feat * inv_feat) Phi s t * c t).
Proof.
  intros Nfeat Sdim Phi c inv_feat s.
  unfold gram_from_Phi.
  transitivity ((inv_feat * inv_feat) *
      sumN Nfeat (fun j =>
        Phi s j * sumN Sdim (fun t => Phi t j * c t))).
  - assert (Hstep :
        sumN Nfeat (fun j => Phi s j *
          (inv_feat * sumN Sdim (fun t => Phi t j * c t)))
        = inv_feat * sumN Nfeat (fun j =>
            Phi s j * sumN Sdim (fun t => Phi t j * c t))).
    { rewrite <- (sumN_scale_l Nfeat inv_feat
          (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
      apply sumN_ext. intros j Hj. ring. }
    rewrite Hstep. ring.
  - assert (Hinner :
        sumN Nfeat (fun j =>
          Phi s j * sumN Sdim (fun t => Phi t j * c t))
        = sumN Sdim (fun t =>
            sumN Nfeat (fun j => Phi s j * Phi t j) * c t)).
    { transitivity (sumN Nfeat (fun j =>
          sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
      - apply sumN_ext. intros j Hj.
        symmetry. apply sumN_scale_l.
      - rewrite sumN_comm.
        apply sumN_ext. intros t Ht.
        transitivity (sumN Nfeat (fun j =>
          (Phi s j * Phi t j) * c t)).
        + apply sumN_ext. intros j Hj. ring.
        + exact (sumN_scale_r Nfeat (c t)
            (fun j => Phi s j * Phi t j)). }
    rewrite Hinner.
    rewrite <- (sumN_scale_l Sdim (inv_feat * inv_feat)
      (fun t => sumN Nfeat (fun j => Phi s j * Phi t j) * c t)).
    apply sumN_ext. intros t Ht. ring.
Qed.

Theorem v0143_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
    /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\
    (forall (Nfeat Sdim : nat) (Phi : Mat) (c : Vec)
            (inv_feat : R) (s : nat),
        inv_feat * sumN Nfeat (fun j => Phi s j *
          (inv_feat * sumN Sdim (fun t => Phi t j * c t)))
        = sumN Sdim (fun t =>
            gram_from_Phi Nfeat (inv_feat * inv_feat) Phi s t * c t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hcoll _]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Htraj.
  - exact Hcoll.
  - exact Step07_kernel_span_projection.
Qed.
