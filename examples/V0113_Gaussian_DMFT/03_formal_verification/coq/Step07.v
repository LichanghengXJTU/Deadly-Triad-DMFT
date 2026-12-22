From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step07_S_tot
  (B_batch LH LU LQ dLH dLU dLQ H U Q h r F t : R) : R :=
  B_batch * ((1 / 2) * (LH + t * dLH) * H
             + (LU + t * dLU) * U
             + (1 / 2) * (LQ + t * dLQ) * Q)
  - B_batch * ((1 / 2) * (LH + t * dLH) * h
               + (LU + t * dLU) * r
               + (1 / 2) * (LQ + t * dLQ) * F)
  + B_batch * ((1 / 2) * H ^ 2 + U ^ 2 + (1 / 2) * Q ^ 2).

Lemma Step07_kernel_span_projection :
  forall (N : nat) (inv_sN : R) (Phi : Mat) (cv : Vec) (s : nat),
    inv_sN * sumN N
      (fun j => Phi s j * (inv_sN * sumN N (fun i => Phi i j * cv i)))
    = sumN N
      (fun tt => gram_from_Phi N (inv_sN * inv_sN) Phi s tt * cv tt).
Proof.
  intros N inv_sN Phi cv s.
  unfold gram_from_Phi.
  assert (Hcomm :
    sumN N (fun j => Phi s j * sumN N (fun i => Phi i j * cv i))
    = sumN N (fun i => (sumN N (fun j => Phi s j * Phi i j)) * cv i)).
  { transitivity
      (sumN N (fun j => sumN N (fun i => Phi s j * (Phi i j * cv i)))).
    - apply sumN_ext; intros j Hj.
      symmetry. apply sumN_scale_l.
    - rewrite sumN_comm.
      apply sumN_ext; intros i Hi.
      transitivity (sumN N (fun j => (Phi s j * Phi i j) * cv i)).
      + apply sumN_ext; intros j Hj; ring.
      + apply sumN_scale_r.
  }
  assert (Hlhs :
    inv_sN * sumN N
      (fun j => Phi s j * (inv_sN * sumN N (fun i => Phi i j * cv i)))
    = (inv_sN * inv_sN) *
      sumN N (fun j => Phi s j * sumN N (fun i => Phi i j * cv i))).
  { transitivity
      (inv_sN * sumN N
        (fun j => inv_sN *
          (Phi s j * sumN N (fun i => Phi i j * cv i)))).
    - apply f_equal. apply sumN_ext; intros j Hj; ring.
    - rewrite sumN_scale_l. ring.
  }
  rewrite Hlhs, Hcomm.
  symmetry.
  transitivity
    (sumN N
      (fun tt => (inv_sN * inv_sN) *
        ((sumN N (fun j => Phi s j * Phi tt j)) * cv tt))).
  { apply sumN_ext; intros tt Htt; ring. }
  apply sumN_scale_l.
Qed.

Theorem v0113_step07_causal_saddle_reduction :
  forall
    (N M : nat) (KB : KernelBlocks)
    (B_batch B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
     yD ytau Fw Fpi Fmu
     Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
     LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (LH LU LQ dLH dLU dLQ H U Q h r F t : R)
    (Phi : Mat) (cv : Vec) (s : nat),
    Step07_S_tot B_batch LH LU LQ dLH dLU dLQ H U Q h r F t
    = Step07_S_tot B_batch LH LU LQ dLH dLU dLQ H U Q h r F 0
      + t * (B_batch * ((1 / 2) * dLH * (H - h)
                        + dLU * (U - r)
                        + (1 / 2) * dLQ * (Q - F)))
    /\ S_collective_pair B_r
         (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
         (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\ (inv_sN * sumN N
          (fun j => Phi s j * (inv_sN * sumN N (fun i => Phi i j * cv i)))
        = sumN N
          (fun tt => gram_from_Phi N (inv_sN * inv_sN) Phi s tt * cv tt)).
Proof.
  intros.
  repeat match goal with |- _ /\ _ => split end.
  - unfold Step07_S_tot.
    field; repeat split; try lra; try nra.
  - pose proof
      (eq16_causal_saddle_traj_and_susceptibility_reduction
         N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - apply Step07_kernel_span_projection.
Qed.
