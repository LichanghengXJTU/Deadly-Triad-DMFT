From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0027_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
          yD ytau Fw Fpi Fmu
          Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
          LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Sfeat : nat) (Phi : Mat) (cvec : nat -> R) (srow : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    inv_sN * sumN N
      (fun j => Phi srow j *
        (inv_sN * sumN Sfeat (fun t => Phi t j * cvec t)))
    = sumN Sfeat
      (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi srow t * cvec t).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Sfeat Phi cvec srow.
  split.
  - exact (proj1 (proj2
      (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
        yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat))).
  - assert (Hj : forall j : nat,
      Phi srow j * sumN Sfeat (fun t => Phi t j * cvec t)
      = sumN Sfeat (fun t => Phi srow j * (Phi t j * cvec t))).
    { intro j. symmetry. apply sumN_scale_l. }
    assert (E2 :
      sumN N (fun j => Phi srow j * sumN Sfeat (fun t => Phi t j * cvec t))
      = sumN Sfeat
          (fun t => sumN N (fun j => (Phi srow j * Phi t j) * cvec t))).
    {
      rewrite (sumN_ext N
        (fun j => Phi srow j * sumN Sfeat (fun t => Phi t j * cvec t))
        (fun j => sumN Sfeat (fun t => Phi srow j * (Phi t j * cvec t)))
        (fun j _ => Hj j)).
      rewrite sumN_comm.
      rewrite (sumN_ext Sfeat
        (fun t => sumN N (fun j => Phi srow j * (Phi t j * cvec t)))
        (fun t => sumN N (fun j => (Phi srow j * Phi t j) * cvec t))).
      2:{ intros t _. apply sumN_ext. intros j _. ring. }
      reflexivity.
    }
    assert (E3 :
      sumN Sfeat (fun t => sumN N (fun j => (Phi srow j * Phi t j) * cvec t))
      = sumN Sfeat (fun t => sumN N (fun j => Phi srow j * Phi t j) * cvec t)).
    { apply sumN_ext. intros t _. apply sumN_scale_r. }
    assert (Hrew :
      sumN N
        (fun j => Phi srow j *
          (inv_sN * sumN Sfeat (fun t => Phi t j * cvec t)))
      = inv_sN * sumN Sfeat
          (fun t => sumN N (fun j => Phi srow j * Phi t j) * cvec t)).
    {
      assert (E1 : forall j : nat,
        Phi srow j * (inv_sN * sumN Sfeat (fun t => Phi t j * cvec t))
        = (Phi srow j * sumN Sfeat (fun t => Phi t j * cvec t)) * inv_sN).
      { intro j. ring. }
      rewrite (sumN_ext N
        (fun j => Phi srow j *
          (inv_sN * sumN Sfeat (fun t => Phi t j * cvec t)))
        (fun j => (Phi srow j *
          sumN Sfeat (fun t => Phi t j * cvec t)) * inv_sN)
        (fun j _ => E1 j)).
      rewrite sumN_scale_r.
      rewrite E2, E3.
      ring.
    }
    rewrite Hrew.
    replace (inv_sN * (inv_sN * sumN Sfeat
      (fun t => sumN N (fun j => Phi srow j * Phi t j) * cvec t)))
      with ((inv_sN * inv_sN) * sumN Sfeat
      (fun t => sumN N (fun j => Phi srow j * Phi t j) * cvec t)) by ring.
    unfold gram_from_Phi.
    assert (Hfac :
      sumN Sfeat
        (fun t => ((inv_sN * inv_sN) *
          sumN N (fun j => Phi srow j * Phi t j)) * cvec t)
      = (inv_sN * inv_sN) * sumN Sfeat
          (fun t => sumN N (fun j => Phi srow j * Phi t j) * cvec t)).
    {
      rewrite (sumN_ext Sfeat
        (fun t => ((inv_sN * inv_sN) *
          sumN N (fun j => Phi srow j * Phi t j)) * cvec t)
        (fun t => (inv_sN * inv_sN) *
          (sumN N (fun j => Phi srow j * Phi t j) * cvec t))).
      2:{ intros t _. ring. }
      apply sumN_scale_l.
    }
    symmetry. exact Hfac.
Qed.
