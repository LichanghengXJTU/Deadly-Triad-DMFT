From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step07_v0181_proj_point :
  forall (Sdim Ndim : nat) (inv_sN inv_N : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * inv_sN = inv_N ->
    inv_sN * sumN Ndim
      (fun j => Phi s j * (inv_sN * sumN Sdim (fun r => Phi r j * c r)))
    = sumN Sdim (fun r => gram_from_Phi Ndim inv_N Phi s r * c r).
Proof.
  intros Sdim Ndim inv_sN inv_N Phi c s Hinv.
  unfold gram_from_Phi.
  assert (Hinner :
    sumN Ndim (fun j => Phi s j * (inv_sN * sumN Sdim (fun r => Phi r j * c r)))
    = inv_sN * sumN Ndim
        (fun j => sumN Sdim (fun r => Phi s j * (Phi r j * c r)))).
  { transitivity
      (sumN Ndim
        (fun j => inv_sN * sumN Sdim (fun r => Phi s j * (Phi r j * c r)))).
    - apply sumN_ext; intros j Hj.
      transitivity
        (inv_sN * (Phi s j * sumN Sdim (fun r => Phi r j * c r))).
      + ring.
      + rewrite <- (sumN_scale_l Sdim (Phi s j)
                       (fun r => Phi r j * c r)).
        reflexivity.
    - apply sumN_scale_l.
  }
  rewrite Hinner.
  transitivity
    (inv_N * sumN Ndim
      (fun j => sumN Sdim (fun r => Phi s j * (Phi r j * c r)))).
  { rewrite <- Hinv. ring. }
  rewrite (sumN_comm Ndim Sdim
             (fun j r => Phi s j * (Phi r j * c r))).
  transitivity
    (sumN Sdim
      (fun r => inv_N * sumN Ndim
        (fun j => Phi s j * (Phi r j * c r)))).
  { symmetry. apply sumN_scale_l. }
  apply sumN_ext; intros r Hr.
  assert (Hsum :
    sumN Ndim (fun j => Phi s j * (Phi r j * c r))
    = (sumN Ndim (fun j => Phi s j * Phi r j)) * c r).
  { transitivity (sumN Ndim (fun j => (Phi s j * Phi r j) * c r)).
    - apply sumN_ext; intros j Hj; ring.
    - apply sumN_scale_r.
  }
  rewrite Hsum.
  ring.
Qed.

Theorem v0181_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN0 inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Sdim Ndim : nat) (inv_sN inv_N : R) (Phi : Mat) (c : Vec),
    inv_sN * inv_sN = inv_N ->
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
       inv_sN * sumN Ndim
         (fun j => Phi s j * (inv_sN * sumN Sdim (fun r => Phi r j * c r)))
       = sumN Sdim (fun r => gram_from_Phi Ndim inv_N Phi s r * c r)).
Proof.
  intros N M KB B_r inv_sN0 inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Sdim Ndim inv_sN inv_N Phi c Hinv.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN0 inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as (Htraj & Hpair & HAC).
    exact Hpair.
  - intros s.
    exact (Step07_v0181_proj_point Sdim Ndim inv_sN inv_N Phi c s Hinv).
Qed.
