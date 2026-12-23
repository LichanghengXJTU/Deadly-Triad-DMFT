From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0229_step07_causal_saddle_reduction :
  forall (N M Sdim : nat)
         (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Phi Psi : Mat) (cw_vec cpi_vec : Vec)
         (Bbatch LH0 dLH LU0 dLU LQ0 dLQ Hval Uval Qval hval rval KinFix Fsq : R),
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
  (forall s : nat,
     inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cw_vec t)))
     = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw_vec t)) /\
  (forall s : nat,
     inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cpi_vec t)))
     = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpi_vec t)) /\
  (forall t : R,
     ( (Bbatch / 2) * (LH0 + dLH * t) * Hval
       + Bbatch * (LU0 + dLU * t) * Uval
       + (Bbatch / 2) * (LQ0 + dLQ * t) * Qval
       - (Bbatch / 2) * (LH0 + dLH * t) * hval
       - Bbatch * (LU0 + dLU * t) * rval
       + (KinFix - (Bbatch / 2) * (LQ0 + dLQ * t) * Fsq) )
     =
     ( (Bbatch / 2) * LH0 * Hval
       + Bbatch * LU0 * Uval
       + (Bbatch / 2) * LQ0 * Qval
       - (Bbatch / 2) * LH0 * hval
       - Bbatch * LU0 * rval
       + (KinFix - (Bbatch / 2) * LQ0 * Fsq)
       + ( (Bbatch / 2) * dLH * (Hval - hval)
           + Bbatch * dLU * (Uval - rval)
           + (Bbatch / 2) * dLQ * (Qval - Fsq) ) * t ) ).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi Psi cw_vec cpi_vec
         Bbatch LH0 dLH LU0 dLU LQ0 dLQ Hval Uval Qval hval rval KinFix Fsq.
  assert (Hgram : forall (n sdim : nat) (inv : R) (A : Mat) (c : Vec) (s : nat),
    inv * sumN n (fun j => A s j * (inv * sumN sdim (fun t => A t j * c t)))
    = sumN sdim (fun t => gram_from_Phi n (inv * inv) A s t * c t)).
  { intros n sdim inv A c s.
    unfold gram_from_Phi.
    assert (Hpull : sumN n (fun j => A s j * (inv * sumN sdim (fun t => A t j * c t)))
                    = sumN n (fun j => inv * (A s j * sumN sdim (fun t => A t j * c t)))).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite Hpull.
    rewrite sumN_scale_l.
    replace (inv * (inv * sumN n (fun j => A s j * sumN sdim (fun t => A t j * c t))))
      with ((inv * inv) * sumN n (fun j => A s j * sumN sdim (fun t => A t j * c t))) by ring.
    assert (Hrew : sumN n (fun j => A s j * sumN sdim (fun t => A t j * c t))
                 = sumN n (fun j => sumN sdim (fun t => A s j * (A t j * c t)))).
    { apply sumN_ext; intros j Hj.
      rewrite <- (sumN_scale_l sdim (A s j) (fun t => A t j * c t)).
      reflexivity. }
    rewrite Hrew.
    rewrite sumN_comm.
    rewrite <- (sumN_scale_l sdim (inv * inv)
      (fun t => sumN n (fun j => A s j * (A t j * c t)))).
    apply sumN_ext; intros t Ht.
    assert (Hinner : sumN n (fun j => A s j * (A t j * c t))
                   = sumN n (fun j => (A s j * A t j) * c t)).
    { apply sumN_ext; intros j Hj; ring. }
    rewrite Hinner.
    rewrite sumN_scale_r.
    ring. }
  repeat match goal with |- _ /\ _ => split end.
  - destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as [_ [Hpair _]].
    exact Hpair.
  - intros s.
    exact (Hgram N Sdim inv_sN Phi cw_vec s).
  - intros s.
    exact (Hgram M Sdim inv_sM Psi cpi_vec s).
  - intros t.
    field; repeat split; try lra; try nra; try (apply Rgt_not_eq, sqrt_lt_R0; lra).
Qed.
