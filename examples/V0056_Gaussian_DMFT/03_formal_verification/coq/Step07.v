From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step07_kernel_span_generic :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c wsec : Vec),
    (forall j, (j < N)%nat ->
       wsec j = inv_sN * sumN Sdim (fun t => Phi t j * c t)) ->
    forall s, (s < Sdim)%nat ->
      inv_sN * sumN N (fun j => Phi s j * wsec j) =
      sumN Sdim (fun t =>
        ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi t j)) * c t).
Proof.
  intros N Sdim inv_sN Phi c wsec Hw s Hs.
  assert (HL1 : sumN N (fun j => Phi s j * wsec j) =
               sumN N (fun j => Phi s j *
                 (inv_sN * sumN Sdim (fun t => Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. rewrite (Hw j Hj). reflexivity. }
  rewrite HL1.
  assert (HL2 : sumN N (fun j => Phi s j *
                     (inv_sN * sumN Sdim (fun t => Phi t j * c t))) =
               inv_sN * sumN N (fun j => Phi s j *
                     sumN Sdim (fun t => Phi t j * c t))).
  { rewrite <- (sumN_scale_l N inv_sN
                 (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t))).
    apply sumN_ext. intros j Hj. ring. }
  rewrite HL2.
  replace (inv_sN * (inv_sN * sumN N (fun j => Phi s j *
                     sumN Sdim (fun t => Phi t j * c t))))
    with ((inv_sN * inv_sN) * sumN N (fun j => Phi s j *
                     sumN Sdim (fun t => Phi t j * c t))) by ring.
  assert (HL3 : sumN N (fun j => Phi s j *
                     sumN Sdim (fun t => Phi t j * c t)) =
               sumN N (fun j => sumN Sdim
                     (fun t => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext. intros j Hj. symmetry. apply sumN_scale_l. }
  rewrite HL3.
  rewrite sumN_comm.
  assert (HL4 : sumN Sdim (fun t => sumN N
                      (fun j => Phi s j * (Phi t j * c t))) =
               sumN Sdim (fun t => sumN N
                      (fun j => (Phi s j * Phi t j) * c t))).
  { apply sumN_ext. intros t Ht. apply sumN_ext. intros j Hj. ring. }
  rewrite HL4.
  assert (HL5 : sumN Sdim (fun t => sumN N
                      (fun j => (Phi s j * Phi t j) * c t)) =
               sumN Sdim (fun t => sumN N
                      (fun j => Phi s j * Phi t j) * c t)).
  { apply sumN_ext. intros t Ht. apply sumN_scale_r. }
  rewrite HL5.
  rewrite <- (sumN_scale_l Sdim (inv_sN * inv_sN)
              (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)).
  apply sumN_ext. intros t Ht. ring.
Qed.

Theorem v0056_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R) (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (cw_sec cpi_sec ceta_sec wsec pisec etasec : Vec),
    (forall j, (j < N)%nat ->
       wsec j = inv_sN * sumN Sdim (fun t => Phi t j * cw_sec t)) ->
    (forall j, (j < M)%nat ->
       pisec j = inv_sM * sumN Sdim (fun t => Psi t j * cpi_sec t)) ->
    (forall j, (j < M)%nat ->
       etasec j = inv_sM * sumN Sdim (fun t => Psi t j * ceta_sec t)) ->
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s, (s < Sdim)%nat ->
       inv_sN * sumN N (fun j => Phi s j * wsec j) =
       sumN Sdim (fun t =>
         gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw_sec t)) /\
    (forall s, (s < Sdim)%nat ->
       inv_sM * sumN M (fun j => Psi s j * pisec j) =
       sumN Sdim (fun t =>
         gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpi_sec t)) /\
    (forall s, (s < Sdim)%nat ->
       inv_sM * sumN M (fun j => Psi s j * etasec j) =
       sumN Sdim (fun t =>
         gram_from_Phi M (inv_sM * inv_sM) Psi s t * ceta_sec t)).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
         Phi Psi cw_sec cpi_sec ceta_sec wsec pisec etasec
         Hwsec Hpisec Hetasec.
  destruct (eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as [Htraj [Hpair HAC]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hpair.
  - intros s Hs. unfold gram_from_Phi.
    apply (step07_kernel_span_generic N Sdim inv_sN Phi cw_sec wsec Hwsec s Hs).
  - intros s Hs. unfold gram_from_Phi.
    apply (step07_kernel_span_generic M Sdim inv_sM Psi cpi_sec pisec Hpisec s Hs).
  - intros s Hs. unfold gram_from_Phi.
    apply (step07_kernel_span_generic M Sdim inv_sM Psi ceta_sec etasec Hetasec s Hs).
Qed.
