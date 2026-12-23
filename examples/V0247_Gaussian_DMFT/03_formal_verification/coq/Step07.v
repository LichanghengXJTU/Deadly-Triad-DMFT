From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0247_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (s : nat) (invPhi : R),
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
  S_collective_pair B_r OP0 L0 = 0 /\
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
    - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
  invPhi * sumN N (fun j => Phi s j * (invPhi * sumN N (fun i => Phi i j * c i))) =
    sumN N (fun i => gram_from_Phi N (invPhi * invPhi) Phi s i * c i).
Proof.
  intros.
  cbv zeta.
  pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq.
  cbv zeta in Heq.
  destruct Heq as [Htraj [Hpair _]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - exact Htraj.
  - unfold gram_from_Phi.
    assert (Hinner :
      forall j,
        Phi s j * (invPhi * sumN N (fun i => Phi i j * c i))
        = sumN N (fun i => invPhi * (Phi s j * (Phi i j * c i)))).
    { intros j. symmetry. rewrite sumN_scale_l. rewrite sumN_scale_l. ring. }
    assert (Hout :
      sumN N (fun j => Phi s j * (invPhi * sumN N (fun i => Phi i j * c i)))
      = sumN N (fun j => sumN N (fun i => invPhi * (Phi s j * (Phi i j * c i))))).
    { apply sumN_ext. intros j Hj. apply Hinner. }
    rewrite Hout.
    rewrite <- (sumN_scale_l N invPhi
      (fun j => sumN N (fun i => invPhi * (Phi s j * (Phi i j * c i))))).
    assert (Hnest :
      sumN N (fun j => invPhi * sumN N (fun i => invPhi * (Phi s j * (Phi i j * c i))))
      = sumN N (fun j => sumN N (fun i => invPhi * (invPhi * (Phi s j * (Phi i j * c i)))))).
    { apply sumN_ext. intros j Hj.
      rewrite <- (sumN_scale_l N invPhi
        (fun i => invPhi * (Phi s j * (Phi i j * c i)))).
      reflexivity. }
    rewrite Hnest.
    rewrite (sumN_comm N N
      (fun j i => invPhi * (invPhi * (Phi s j * (Phi i j * c i))))).
    apply sumN_ext. intros i Hi.
    assert (Hij :
      sumN N (fun j => invPhi * (invPhi * (Phi s j * (Phi i j * c i))))
      = sumN N (fun j => ((invPhi * invPhi) * (Phi s j * Phi i j)) * c i)).
    { apply sumN_ext. intros j Hj. ring. }
    rewrite Hij.
    rewrite (sumN_scale_r N (c i)
      (fun j => (invPhi * invPhi) * (Phi s j * Phi i j))).
    rewrite (sumN_scale_l N (invPhi * invPhi)
      (fun j => Phi s j * Phi i j)).
    reflexivity.
Qed.
