From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0222_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall t : nat,
      inv_sN * sumN N (fun j : nat => Phi t j * (inv_sN * sumN Sdim (fun s : nat => Phi s j * c s)))
      = sumN Sdim (fun s : nat => gram_from_Phi N (inv_sN * inv_sN) Phi t s * c s)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c.
  split.
  - exact (proj1 (proj2
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat))).
  - intros t.
    unfold gram_from_Phi.
    assert (H1 :
      sumN N (fun j : nat => Phi t j * (inv_sN * sumN Sdim (fun s : nat => Phi s j * c s)))
      = inv_sN * sumN N (fun j : nat => Phi t j * sumN Sdim (fun s : nat => Phi s j * c s))).
    { rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros j Hj.
      ring. }
    rewrite H1.
    assert (H2 :
      sumN N (fun j : nat => Phi t j * sumN Sdim (fun s : nat => Phi s j * c s))
      = sumN Sdim (fun s : nat => sumN N (fun j : nat => Phi t j * (Phi s j * c s)))).
    { rewrite <- (sumN_comm N Sdim (fun j : nat => fun s : nat => Phi t j * (Phi s j * c s))).
      apply sumN_ext.
      intros j Hj.
      rewrite <- sumN_scale_l.
      reflexivity. }
    rewrite H2.
    replace (inv_sN * (inv_sN * sumN Sdim (fun s : nat => sumN N (fun j : nat => Phi t j * (Phi s j * c s)))))
      with ((inv_sN * inv_sN) * sumN Sdim (fun s : nat => sumN N (fun j : nat => Phi t j * (Phi s j * c s)))) by ring.
    rewrite <- sumN_scale_l.
    apply sumN_ext.
    intros s Hs.
    assert (Hinner2 :
      sumN N (fun j : nat => Phi t j * (Phi s j * c s))
      = (sumN N (fun j : nat => Phi t j * Phi s j)) * c s).
    { rewrite <- sumN_scale_r.
      apply sumN_ext.
      intros j Hj.
      ring. }
    rewrite Hinner2.
    ring.
Qed.
