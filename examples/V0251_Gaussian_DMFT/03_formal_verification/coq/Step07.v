From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0251_step07_causal_saddle_reduction :
  forall
    (N M Ssec : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cvec wvec : Vec) (sp : nat),
    (sp < Ssec)%nat ->
    (forall j, (j < N)%nat ->
      wvec j = inv_sN * sumN Ssec (fun t => Phi t j * cvec t)) ->
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    inv_sN * sumN N (fun j => wvec j * Phi sp j) =
      sumN Ssec (fun t =>
        gram_from_Phi N (inv_sN * inv_sN) Phi sp t * cvec t).
Proof.
  intros N M Ssec KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
    w_R X Xhat Phi cvec wvec sp Hsp Hw.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
        w_R X Xhat) as [Htraj [Hpair HAC]].
    exact Hpair.
  - unfold gram_from_Phi.
    assert (Hw_sum :
      sumN N (fun j => wvec j * Phi sp j) =
      sumN N (fun j =>
        (inv_sN * sumN Ssec (fun t => Phi t j * cvec t)) * Phi sp j)).
    { apply sumN_ext. intros j Hj. rewrite (Hw j Hj). reflexivity. }
    rewrite Hw_sum.
    assert (Hfactor :
      sumN N (fun j =>
        (inv_sN * sumN Ssec (fun t => Phi t j * cvec t)) * Phi sp j) =
      inv_sN * sumN N (fun j =>
        sumN Ssec (fun t => Phi t j * cvec t) * Phi sp j)).
    { rewrite <- (sumN_scale_l N inv_sN
         (fun j => sumN Ssec (fun t => Phi t j * cvec t) * Phi sp j)).
      apply sumN_ext. intros j Hj. ring. }
    rewrite Hfactor.
    replace (inv_sN * (inv_sN * sumN N (fun j =>
        sumN Ssec (fun t => Phi t j * cvec t) * Phi sp j)))
      with ((inv_sN * inv_sN) * sumN N (fun j =>
        sumN Ssec (fun t => Phi t j * cvec t) * Phi sp j)) by ring.
    assert (Hpush :
      sumN N (fun j =>
        sumN Ssec (fun t => Phi t j * cvec t) * Phi sp j) =
      sumN N (fun j =>
        sumN Ssec (fun t => (Phi t j * cvec t) * Phi sp j))).
    { apply sumN_ext. intros j Hj.
      rewrite <- sumN_scale_r. reflexivity. }
    rewrite Hpush.
    rewrite (sumN_comm N Ssec
      (fun j t => (Phi t j * cvec t) * Phi sp j)).
    assert (Hinner :
      forall t,
        sumN N (fun j => (Phi t j * cvec t) * Phi sp j) =
        (sumN N (fun j => Phi sp j * Phi t j)) * cvec t).
    { intros t.
      transitivity (sumN N (fun j => (Phi sp j * Phi t j) * cvec t)).
      - apply sumN_ext. intros j Hj. ring.
      - apply sumN_scale_r. }
    assert (Hswap :
      sumN Ssec (fun t =>
        sumN N (fun j => (Phi t j * cvec t) * Phi sp j)) =
      sumN Ssec (fun t =>
        (sumN N (fun j => Phi sp j * Phi t j)) * cvec t)).
    { apply sumN_ext. intros t Ht. apply Hinner. }
    rewrite Hswap.
    assert (Hright :
      sumN Ssec (fun t =>
        ((inv_sN * inv_sN) * sumN N (fun j => Phi sp j * Phi t j)) * cvec t) =
      (inv_sN * inv_sN) * sumN Ssec (fun t =>
        (sumN N (fun j => Phi sp j * Phi t j)) * cvec t)).
    { transitivity (sumN Ssec (fun t =>
          (inv_sN * inv_sN) *
            ((sumN N (fun j => Phi sp j * Phi t j)) * cvec t))).
      - apply sumN_ext. intros t Ht. ring.
      - apply sumN_scale_l. }
    rewrite Hright.
    reflexivity.
Qed.
