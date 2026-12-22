From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_span_projection :
  forall (S N : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * dot N (fun j => Phi s j)
                (fun j => inv_sN * dot S (fun t => Phi t j) c)
    = dot S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t) c.
Proof.
  intros S N inv_sN Phi c s.
  unfold dot, gram_from_Phi.
  rewrite <- (sumN_scale_l N inv_sN
     (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t)))).
  assert (Hstep : forall j : nat,
      inv_sN * (Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t)))
      = inv_sN * inv_sN * sumN S (fun t => Phi s j * (Phi t j * c t))).
  { intros j.
    rewrite (sumN_scale_l S (Phi s j) (fun t => Phi t j * c t)).
    ring. }
  rewrite (sumN_ext N
      (fun j => inv_sN * (Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t))))
      (fun j => inv_sN * inv_sN * sumN S (fun t => Phi s j * (Phi t j * c t)))
      (fun j Hj => Hstep j)).
  rewrite (sumN_scale_l N (inv_sN * inv_sN)
     (fun j => sumN S (fun t => Phi s j * (Phi t j * c t)))).
  rewrite (sumN_comm N S (fun j t => Phi s j * (Phi t j * c t))).
  rewrite <- (sumN_scale_l S (inv_sN * inv_sN)
     (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))).
  apply sumN_ext.
  intros t Ht.
  assert (Hinner : sumN N (fun j => Phi s j * (Phi t j * c t))
                 = sumN N (fun j => (Phi s j * Phi t j) * c t)).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hinner.
  rewrite (sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)).
  ring.
Qed.

Theorem v0062_step07_causal_saddle_reduction :
  forall (S N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Phi Psi : Mat) (cwv cpiv cetav : Vec)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3),
      S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
      S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
      (forall s : nat,
        inv_sN * dot N (fun j => Phi s j)
          (fun j => inv_sN * dot S (fun t => Phi t j) cwv)
        = dot S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t) cwv) /\
      (forall s : nat,
        inv_sM * dot M (fun j => Psi s j)
          (fun j => inv_sM * dot S (fun t => Psi t j) cpiv)
        = dot S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t) cpiv) /\
      (forall s : nat,
        inv_sM * dot M (fun j => Psi s j)
          (fun j => inv_sM * dot S (fun t => Psi t j) cetav)
        = dot S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t) cetav).
Proof.
  intros S N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Phi Psi cwv cpiv cetav Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat.
  destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as [Htraj [Hpair _]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact Htraj.
  - exact Hpair.
  - intros s. exact (step07_kernel_span_projection S N inv_sN Phi cwv s).
  - intros s. exact (step07_kernel_span_projection S M inv_sM Psi cpiv s).
  - intros s. exact (step07_kernel_span_projection S M inv_sM Psi cetav s).
Qed.
