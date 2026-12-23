From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_span_projection :
  forall (N Sdim : nat) (Phi : Mat) (c : Vec) (s : nat) (invN : R),
    (s < Sdim)%nat ->
    invN * sumN N (fun n : nat => Phi s n * (invN * sumN Sdim (fun t : nat => Phi t n * c t)))
    = sumN Sdim (fun t : nat => gram_from_Phi N (invN * invN) Phi s t * c t).
Proof.
  intros N Sdim Phi c s invN Hs.
  assert (Hsum_ext : forall n : nat, (n < N)%nat ->
    Phi s n * (invN * sumN Sdim (fun t : nat => Phi t n * c t)) =
    invN * (Phi s n * sumN Sdim (fun t : nat => Phi t n * c t))).
  { intros n Hn. ring. }
  assert (Hsum :
    sumN N (fun n : nat => Phi s n * (invN * sumN Sdim (fun t : nat => Phi t n * c t))) =
    invN * sumN N (fun n : nat => Phi s n * sumN Sdim (fun t : nat => Phi t n * c t))).
  { rewrite (sumN_ext N (fun n : nat => Phi s n * (invN * sumN Sdim (fun t : nat => Phi t n * c t)))
                         (fun n : nat => invN * (Phi s n * sumN Sdim (fun t : nat => Phi t n * c t)))
                         Hsum_ext).
    exact (sumN_scale_l N invN (fun n : nat => Phi s n * sumN Sdim (fun t : nat => Phi t n * c t))). }
  assert (Hinner1 :
    sumN N (fun n : nat => Phi s n * sumN Sdim (fun t : nat => Phi t n * c t)) =
    sumN N (fun n : nat => sumN Sdim (fun t : nat => Phi s n * (Phi t n * c t)))).
  { apply sumN_ext; intros n Hn.
    symmetry.
    exact (sumN_scale_l Sdim (Phi s n) (fun t : nat => Phi t n * c t)). }
  assert (Hinner2 :
    sumN N (fun n : nat => sumN Sdim (fun t : nat => Phi s n * (Phi t n * c t))) =
    sumN Sdim (fun t : nat => sumN N (fun n : nat => Phi s n * (Phi t n * c t)))).
  { exact (sumN_comm N Sdim (fun n t => Phi s n * (Phi t n * c t))). }
  assert (Hinner3 :
    sumN Sdim (fun t : nat => sumN N (fun n : nat => Phi s n * (Phi t n * c t))) =
    sumN Sdim (fun t : nat => (sumN N (fun n : nat => Phi s n * Phi t n)) * c t)).
  { apply sumN_ext; intros t Ht.
    assert (Ht1 : sumN N (fun n : nat => Phi s n * (Phi t n * c t)) =
                   sumN N (fun n : nat => (Phi s n * Phi t n) * c t)).
    { apply sumN_ext; intros n Hn; ring. }
    rewrite Ht1.
    exact (sumN_scale_r N (c t) (fun n : nat => Phi s n * Phi t n)). }
  assert (Hswap :
    sumN N (fun n : nat => Phi s n * sumN Sdim (fun t : nat => Phi t n * c t)) =
    sumN Sdim (fun t : nat => (sumN N (fun n : nat => Phi s n * Phi t n)) * c t)).
  { exact (eq_trans Hinner1 (eq_trans Hinner2 Hinner3)). }
  assert (Hlhs :
    invN * sumN N (fun n : nat => Phi s n * (invN * sumN Sdim (fun t : nat => Phi t n * c t))) =
    invN * (invN * sumN Sdim (fun t : nat => (sumN N (fun n : nat => Phi s n * Phi t n)) * c t))).
  { rewrite Hsum, Hswap. reflexivity. }
  assert (Hrhs :
    sumN Sdim (fun t : nat => gram_from_Phi N (invN * invN) Phi s t * c t) =
    invN * (invN * sumN Sdim (fun t : nat => (sumN N (fun n : nat => Phi s n * Phi t n)) * c t))).
  { unfold gram_from_Phi.
    assert (Hgr : sumN Sdim
      (fun t : nat => ((invN * invN) * sumN N (fun j : nat => Phi s j * Phi t j)) * c t) =
      sumN Sdim
      (fun t : nat => (invN * invN) * ((sumN N (fun n : nat => Phi s n * Phi t n)) * c t))).
    { apply sumN_ext; intros t Ht.
      change (((invN * invN) * sumN N (fun j : nat => Phi s j * Phi t j)) * c t =
              (invN * invN) * ((sumN N (fun j : nat => Phi s j * Phi t j)) * c t)).
      ring. }
    rewrite Hgr.
    rewrite (sumN_scale_l Sdim (invN * invN)
      (fun t : nat => (sumN N (fun n : nat => Phi s n * Phi t n)) * c t)).
    ring. }
  rewrite Hlhs, Hrhs. reflexivity.
Qed.

Theorem v0211_step07_causal_saddle_reduction :
  forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall (Sdim : nat) (Phi : Mat) (c : Vec) (s : nat) (invN : R),
       (s < Sdim)%nat ->
       invN * sumN N (fun n : nat => Phi s n * (invN * sumN Sdim (fun t : nat => Phi t n * c t)))
       = sumN Sdim (fun t : nat => gram_from_Phi N (invN * invN) Phi s t * c t)).
Proof.
  intros N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat.
  repeat match goal with |- _ /\ _ => split end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as H16.
    cbn zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - intros Sdim Phi c s invN Hs.
    exact (step07_kernel_span_projection N Sdim Phi c s invN Hs).
Qed.
