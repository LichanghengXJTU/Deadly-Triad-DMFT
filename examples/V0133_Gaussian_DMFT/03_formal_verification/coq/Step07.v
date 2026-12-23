From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0133_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall (S : nat) (Phi : Mat) (c : Vec) (s : nat),
      inv_sN * sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c t)))
      =
      sumN S (fun t : nat =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - intros S Phi c s.
    unfold gram_from_Phi.
    assert (H1 : sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN S (fun t : nat => Phi t j * c t)))
      = inv_sN * sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t))).
    { transitivity (sumN N (fun j : nat =>
        inv_sN * (Phi s j * sumN S (fun t : nat => Phi t j * c t)))).
      - apply sumN_ext; intros j Hj; ring.
      - apply sumN_scale_l. }
    rewrite H1.
    assert (H2 : inv_sN * (inv_sN * sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t)))
      = inv_sN * inv_sN * sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t))) by ring.
    rewrite H2.
    assert (H3 : sumN N (fun j : nat =>
        Phi s j * sumN S (fun t : nat => Phi t j * c t))
      = sumN N (fun j : nat =>
        sumN S (fun t : nat => Phi s j * (Phi t j * c t)))).
    { apply sumN_ext; intros j Hj.
      symmetry.
      apply sumN_scale_l. }
    rewrite H3.
    rewrite sumN_comm.
    assert (H4 : sumN S (fun t : nat =>
        sumN N (fun j : nat => Phi s j * (Phi t j * c t)))
      = sumN S (fun t : nat =>
        sumN N (fun j : nat => Phi s j * Phi t j) * c t)).
    { apply sumN_ext; intros t Ht.
      transitivity (sumN N (fun j : nat => (Phi s j * Phi t j) * c t)).
      - apply sumN_ext; intros j Hj; ring.
      - apply sumN_scale_r. }
    rewrite H4.
    assert (H5 : sumN S (fun t : nat =>
        (inv_sN * inv_sN * sumN N (fun j : nat => Phi s j * Phi t j)) * c t)
      = inv_sN * inv_sN * sumN S (fun t : nat =>
        sumN N (fun j : nat => Phi s j * Phi t j) * c t)).
    { transitivity (sumN S (fun t : nat =>
        (inv_sN * inv_sN) *
        (sumN N (fun j : nat => Phi s j * Phi t j) * c t))).
      - apply sumN_ext; intros t Ht; ring.
      - apply sumN_scale_l. }
    rewrite H5.
    reflexivity.
Qed.
