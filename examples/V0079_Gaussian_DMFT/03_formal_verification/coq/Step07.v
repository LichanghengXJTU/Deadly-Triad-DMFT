From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_kernel_from_c (Sdim N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s : nat =>
    sumN Sdim (fun t : nat =>
      gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t).

Definition step07_V_from_c (Sdim N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) : Vec :=
  fun s : nat =>
    inv_sN * sumN N (fun j : nat =>
      Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t))).

Lemma step07_kernel_projection_identity :
  forall (Sdim N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_V_from_c Sdim N inv_sN Phi c s =
    step07_kernel_from_c Sdim N inv_sN Phi c s.
Proof.
  intros Sdim N inv_sN Phi c s.
  unfold step07_V_from_c, step07_kernel_from_c, gram_from_Phi.
  assert (H1 :
    sumN N (fun j : nat =>
      Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c t))) =
    sumN N (fun j : nat =>
      inv_sN * (Phi s j * sumN Sdim (fun t : nat => Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite H1.
  rewrite sumN_scale_l.
  replace (inv_sN * (inv_sN *
      sumN N (fun j : nat =>
        Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))))
    with ((inv_sN * inv_sN) *
      sumN N (fun j : nat =>
        Phi s j * sumN Sdim (fun t : nat => Phi t j * c t))) by ring.
  assert (H2 :
    sumN N (fun j : nat =>
      Phi s j * sumN Sdim (fun t : nat => Phi t j * c t)) =
    sumN N (fun j : nat =>
      sumN Sdim (fun t : nat => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext. intros j Hj.
    symmetry. apply sumN_scale_l. }
  rewrite H2.
  rewrite sumN_comm.
  rewrite <- sumN_scale_l.
  apply sumN_ext. intros t Ht.
  assert (H3 :
    sumN N (fun j : nat => Phi s j * (Phi t j * c t)) =
    sumN N (fun j : nat => (Phi s j * Phi t j) * c t)).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite H3.
  rewrite sumN_scale_r.
  ring.
Qed.

Theorem v0079_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
          yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param4) (Phi : Mat) (c_span : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
      step07_V_from_c Sdim N inv_sN Phi c_span s =
      step07_kernel_from_c Sdim N inv_sN Phi c_span s).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c_span.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
        yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R
        (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
        (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - intros s.
    exact (step07_kernel_projection_identity Sdim N inv_sN Phi c_span s).
Qed.
