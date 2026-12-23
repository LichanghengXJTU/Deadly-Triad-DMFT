From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_gram_projection_identity :
  forall (N S : nat) (inv : R) (A : Mat) (c : nat -> R) (s : nat),
    inv * sumN N (fun j => A s j * (inv * sumN S (fun t => A t j * c t)))
    = dot S (fun t => gram_from_Phi N (inv * inv) A s t) c.
Proof.
  intros N S inv A c s.
  unfold dot, gram_from_Phi.
  assert (Hinside :
    sumN N (fun j => A s j * (inv * sumN S (fun t => A t j * c t)))
    = inv * sumN N (fun j => A s j * sumN S (fun t => A t j * c t))).
  { rewrite <- (sumN_scale_l N inv
                  (fun j => A s j * sumN S (fun t => A t j * c t))).
    apply sumN_ext. intros j Hj. ring. }
  rewrite Hinside.
  assert (Hswap :
    sumN N (fun j => A s j * sumN S (fun t => A t j * c t))
    = sumN S (fun t => sumN N (fun j => A s j * A t j) * c t)).
  { transitivity
      (sumN N (fun j => sumN S (fun t => A s j * (A t j * c t)))).
    - apply sumN_ext. intros j Hj.
      symmetry. apply sumN_scale_l.
    - transitivity
        (sumN S (fun t => sumN N (fun j => A s j * (A t j * c t)))).
      + apply sumN_comm.
      + apply sumN_ext. intros t Ht.
        rewrite <- (sumN_scale_r N (c t) (fun j => A s j * A t j)).
        apply sumN_ext. intros j Hj. ring. }
  rewrite Hswap.
  transitivity
    ((inv * inv) * sumN S
       (fun t => sumN N (fun j => A s j * A t j) * c t)).
  { ring. }
  { rewrite <- (sumN_scale_l S (inv * inv)
                  (fun t => sumN N (fun j => A s j * A t j) * c t)).
    apply sumN_ext. intros t Ht. ring. }
Qed.

Theorem v0176_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (c_phi_vec c_psi_vec : nat -> R),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
       inv_sN * sumN N (fun j => Phi s j *
          (inv_sN * sumN S (fun t => Phi t j * c_phi_vec t)))
       = dot S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t)
           c_phi_vec) /\
    (forall s : nat,
       inv_sM * sumN M (fun j => Psi s j *
          (inv_sM * sumN S (fun t => Psi t j * c_psi_vec t)))
       = dot S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t)
           c_psi_vec).
Proof.
  intros N M S KB B_r inv_sN inv_sM gamma kw kpi kmu
         cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi Psi c_phi_vec c_psi_vec.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
        yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    simpl in H16.
    destruct H16 as [_ [Hcoll _]].
    exact Hcoll.
  - intro s.
    apply (Step07_gram_projection_identity N S inv_sN Phi c_phi_vec s).
  - intro s.
    apply (Step07_gram_projection_identity M S inv_sM Psi c_psi_vec s).
Qed.
