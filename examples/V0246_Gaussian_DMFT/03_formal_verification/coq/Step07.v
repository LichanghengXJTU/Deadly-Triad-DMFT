From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_v0246_pairField
    (LH dLH LU dLU LQ dLQ Hval Uval Qval tbar : R) : R :=
  (LH + tbar * dLH) * Hval
  + 2 * (LU + tbar * dLU) * Uval
  + (LQ + tbar * dLQ) * Qval.

Definition Step07_v0246_pairPath
    (LH dLH LU dLU LQ dLQ hval rval Fsq tbar : R) : R :=
  (LH + tbar * dLH) * hval
  + 2 * (LU + tbar * dLU) * rval
  + (LQ + tbar * dLQ) * Fsq.

Definition Step07_v0246_gateaux_expr
    (Bbatch LH dLH LU dLU LQ dLQ
     Hval Uval Qval hval rval Fsq tbar : R) : R :=
  - (Bbatch / 2) * Step07_v0246_pairField LH dLH LU dLU LQ dLQ Hval Uval Qval tbar
  + (Bbatch * Step07_v0246_pairField LH dLH LU dLU LQ dLQ Hval Uval Qval tbar
     + (Hval * Hval + Uval * Uval + Qval * Qval))
  - (Bbatch / 2) * Step07_v0246_pairPath LH dLH LU dLU LQ dLQ hval rval Fsq tbar.

Theorem v0246_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Bbatch LH dLH LU dLU LQ dLQ Hval Uval Qval hval rval Fsq : R)
    (Phi : Mat) (c_w : Vec),
    (Step07_v0246_gateaux_expr Bbatch LH dLH LU dLU LQ dLQ
       Hval Uval Qval hval rval Fsq 1
     - Step07_v0246_gateaux_expr Bbatch LH dLH LU dLU LQ dLQ
       Hval Uval Qval hval rval Fsq 0
     = (Bbatch / 2) * (dLH * (Hval - hval))
       + Bbatch * (dLU * (Uval - rval))
       + (Bbatch / 2) * (dLQ * (Qval - Fsq)))
    /\
    (S_collective_pair B_r
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0)
    /\
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
       (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
       (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
     = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt))
    /\
    (forall s : nat,
       inv_sN * sumN N (fun j : nat =>
         Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c_w t)))
       =
       sumN Sdim (fun t : nat =>
         gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Bbatch LH dLH LU dLU LQ dLQ Hval Uval Qval hval rval Fsq Phi c_w.

  pose proof
    (eq16_causal_saddle_traj_and_susceptibility_reduction
       N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
       yD ytau Fw Fpi Fmu
       Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
       LUwd LUwt LUpd LUpt LUmd LUmt
       w_R X Xhat) as H16.
  cbv zeta in H16.
  destruct H16 as [Htraj [Hcoll Hac]].

  repeat match goal with
         | |- _ /\ _ => split
         end.

  - unfold Step07_v0246_gateaux_expr,
           Step07_v0246_pairField,
           Step07_v0246_pairPath.
    field; lra.

  - exact Hcoll.

  - exact Htraj.

  - intros s.
    unfold gram_from_Phi.
    assert (H1 :
      inv_sN * sumN N (fun j : nat =>
        Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c_w t)))
      =
      sumN N (fun j : nat =>
        inv_sN * (Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c_w t))))).
    { symmetry. apply sumN_scale_l. }
    rewrite H1; clear H1.

    assert (H2 :
      sumN N (fun j : nat =>
        inv_sN * (Phi s j * (inv_sN * sumN Sdim (fun t : nat => Phi t j * c_w t))))
      =
      sumN N (fun j : nat =>
        sumN Sdim (fun t : nat =>
          (inv_sN * inv_sN) * (Phi s j * Phi t j) * c_w t))).
    { apply sumN_ext. intros j Hj.
      transitivity ((inv_sN * inv_sN * Phi s j) *
                    sumN Sdim (fun t : nat => Phi t j * c_w t)).
      - ring.
      - rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN * Phi s j)
                      (fun t : nat => Phi t j * c_w t)).
        apply sumN_ext. intros t Ht. ring.
    }
    rewrite H2; clear H2.

    rewrite sumN_comm.
    apply sumN_ext. intros t Ht.
    transitivity (((inv_sN * inv_sN) * c_w t) *
                  sumN N (fun j : nat => Phi s j * Phi t j)).
    + rewrite <- (sumN_scale_l N ((inv_sN * inv_sN) * c_w t)
                    (fun j : nat => Phi s j * Phi t j)).
      apply sumN_ext. intros j Hj. ring.
    + ring.
Qed.
