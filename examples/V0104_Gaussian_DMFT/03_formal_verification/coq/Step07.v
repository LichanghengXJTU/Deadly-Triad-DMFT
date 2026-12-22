From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0104_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3) (Phi : Mat) (c : Vec),
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
  (S_collective_pair B_r OP0 L0 = 0 /\
   (forall s : nat,
      inv_sN * sumN N
        (fun j => Phi s j * (inv_sN * sumN N (fun k => Phi k j * c k)))
      = sumN N
        (fun k => gram_from_Phi N (inv_sN * inv_sN) Phi s k * c k))).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi c.
  cbv zeta.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - intros s.
    unfold gram_from_Phi.
    set (aa := inv_sN).
    assert (H1 :
      aa * sumN N
        (fun j => Phi s j * (aa * sumN N (fun k => Phi k j * c k)))
      = aa * sumN N
        (fun j => aa * (Phi s j * sumN N (fun k => Phi k j * c k)))).
    { apply (f_equal (fun z : R => aa * z)).
      apply sumN_ext.
      intros j Hj.
      ring.
    }
    rewrite H1.
    rewrite sumN_scale_l.
    assert (Hinner : forall j,
      Phi s j * sumN N (fun k => Phi k j * c k)
      = sumN N (fun k => Phi s j * (Phi k j * c k))).
    { intro j.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros k Hk.
      ring.
    }
    assert (Hswap :
      sumN N (fun j => Phi s j * sumN N (fun k => Phi k j * c k))
      = sumN N (fun k => sumN N (fun j => Phi s j * (Phi k j * c k)))).
    { transitivity
        (sumN N (fun j => sumN N (fun k => Phi s j * (Phi k j * c k)))).
      - apply sumN_ext.
        intros j Hj.
        apply Hinner.
      - apply sumN_comm.
    }
    rewrite Hswap.
    assert (Hinner2 : forall k,
      sumN N (fun j => Phi s j * (Phi k j * c k))
      = sumN N (fun j => Phi s j * Phi k j) * c k).
    { intro k.
      transitivity (sumN N (fun j => (Phi s j * Phi k j) * c k)).
      - apply sumN_ext.
        intros j Hj.
        ring.
      - apply sumN_scale_r.
    }
    assert (H2 :
      sumN N (fun k => sumN N (fun j => Phi s j * (Phi k j * c k)))
      = sumN N (fun k => (sumN N (fun j => Phi s j * Phi k j)) * c k)).
    { apply sumN_ext.
      intros k Hk.
      apply Hinner2.
    }
    rewrite H2.
    assert (Hmid :
      aa * (aa * sumN N (fun k => (sumN N (fun j => Phi s j * Phi k j)) * c k))
      = sumN N (fun k => ((aa * aa) * sumN N (fun j => Phi s j * Phi k j)) * c k)).
    { replace
        (aa * (aa * sumN N (fun k => (sumN N (fun j => Phi s j * Phi k j)) * c k)))
        with
        ((aa * aa) * sumN N (fun k => (sumN N (fun j => Phi s j * Phi k j)) * c k))
        by ring.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros k Hk.
      ring.
    }
    exact Hmid.
Qed.
