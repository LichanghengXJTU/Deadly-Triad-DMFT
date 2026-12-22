From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0122_step07_causal_saddle_reduction
  (N M : nat) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
  (LUwd LUwt LUpd LUpt LUmd LUmt : R)
  (w_R : Vec) (X Xhat : Param3)
  (Phi : Mat) (c : Vec) (s : nat) :
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
  S_collective_pair B_r OP0 L0 = 0 /\
  inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN N (fun k => Phi k j * c k)))
    = sumN N (fun k => gram_from_Phi N (inv_sN * inv_sN) Phi s k * c k).
Proof.
  cbv zeta.
  split.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq.
    cbv zeta in Heq.
    destruct Heq as [_ [Hcoll _]].
    exact Hcoll.
  - assert (Hstep1 :
        inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN N (fun k => Phi k j * c k)))
        = inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN N (fun k => Phi k j * c k)))).
    { assert (Hext1 :
          sumN N (fun j => Phi s j * (inv_sN * sumN N (fun k => Phi k j * c k)))
          = sumN N (fun j => inv_sN * (Phi s j * sumN N (fun k => Phi k j * c k)))).
      { apply sumN_ext. intros j Hj. ring. }
      rewrite Hext1.
      rewrite sumN_scale_l.
      reflexivity. }
    rewrite Hstep1.
    assert (Hinner :
        sumN N (fun j => Phi s j * sumN N (fun k => Phi k j * c k))
        = sumN N (fun k => (sumN N (fun j => Phi s j * Phi k j)) * c k)).
    { assert (Hext2 :
          sumN N (fun j => Phi s j * sumN N (fun k => Phi k j * c k))
          = sumN N (fun j => sumN N (fun k => Phi s j * (Phi k j * c k)))).
      { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
      rewrite Hext2.
      rewrite sumN_comm.
      apply sumN_ext. intros k Hk.
      assert (Hext3 :
          sumN N (fun j => Phi s j * (Phi k j * c k))
          = sumN N (fun j => (Phi s j * Phi k j) * c k)).
      { apply sumN_ext. intros j Hj. ring. }
      rewrite Hext3.
      apply sumN_scale_r. }
    rewrite Hinner.
    assert (Hfinal :
        inv_sN * (inv_sN * sumN N (fun k => (sumN N (fun j => Phi s j * Phi k j)) * c k))
        = sumN N (fun k => (inv_sN * inv_sN) * ((sumN N (fun j => Phi s j * Phi k j)) * c k))).
    { transitivity ((inv_sN * inv_sN) *
          sumN N (fun k => (sumN N (fun j => Phi s j * Phi k j)) * c k)).
      - ring.
      - symmetry. apply sumN_scale_l. }
    rewrite Hfinal.
    apply sumN_ext. intros k Hk.
    unfold gram_from_Phi.
    ring.
Qed.
