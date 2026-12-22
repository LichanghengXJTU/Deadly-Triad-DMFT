From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_w_from_c (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_sN * sumN Sdim (fun t => Phi t j * c t).

Definition Step07_V_from_w (Sdim N : nat) (inv_sN : R) (Phi : Mat) (w : Vec) : Vec :=
  fun s => inv_sN * sumN N (fun j => Phi s j * w j).

Definition Step07_K_from_c (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s => sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).

Lemma Step07_kernel_projection :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    Step07_V_from_w Sdim N inv_sN Phi (Step07_w_from_c N Sdim inv_sN Phi c) s
    = Step07_K_from_c N Sdim inv_sN Phi c s.
Proof.
  intros N Sdim inv_sN Phi c s.
  unfold Step07_V_from_w, Step07_w_from_c, Step07_K_from_c, gram_from_Phi.

  assert (Hinner :
    sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    = inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
  { transitivity
      (sumN N (fun j => inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * c t)))).
    - apply sumN_ext; intros j Hj; ring.
    - apply sumN_scale_l. }
  rewrite Hinner.
  replace
    (inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))))
    with ((inv_sN * inv_sN) *
          sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))) by ring.

  assert (HY :
    sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))
    = sumN Sdim (fun t =>
        sumN N (fun j => Phi s j * (Phi t j * c t)))).
  { transitivity
      (sumN N (fun j =>
        sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
    - apply sumN_ext; intros j Hj.
      symmetry. apply sumN_scale_l.
    - apply sumN_comm. }
  rewrite HY.

  rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
    (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))).

  apply sumN_ext; intros t Ht.

  assert (Ht_inner :
    sumN N (fun j => Phi s j * (Phi t j * c t))
    = (sumN N (fun j => Phi s j * Phi t j)) * c t).
  { transitivity (sumN N (fun j => (Phi s j * Phi t j) * c t)).
    - apply sumN_ext; intros j Hj; ring.
    - apply sumN_scale_r. }
  rewrite Ht_inner.
  ring.
Qed.

Theorem v0114_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_w : Vec) (s : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    Step07_V_from_w Sdim N inv_sN Phi (Step07_w_from_c N Sdim inv_sN Phi c_w) s
    = Step07_K_from_c N Sdim inv_sN Phi c_w s.
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_w s.
  split.
  - destruct
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat)
      as [Htraj [Hcoll Hac]].
    exact Hcoll.
  - apply Step07_kernel_projection.
Qed.
