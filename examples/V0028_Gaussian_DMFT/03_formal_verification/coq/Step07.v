From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_Vproj (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat) : R :=
  inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)).

Definition step07_Kc (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat) : R :=
  sumN Sdim (fun t => gram_from_Phi N inv_sN Phi s t * c t).

Lemma step07_kernel_span_projection :
  forall (N Sdim : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    step07_Vproj N Sdim inv_sN Phi c s =
    step07_Kc N Sdim inv_sN Phi c s.
Proof.
  intros N Sdim inv_sN Phi c s.
  unfold step07_Vproj, step07_Kc, gram_from_Phi.
  assert (Hext1 :
    sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c t)) =
    sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t)))).
  { apply sumN_ext; intros j Hj; symmetry; apply sumN_scale_l. }
  rewrite Hext1.
  rewrite (sumN_comm N Sdim (fun j t => Phi s j * (Phi t j * c t))).
  rewrite <- (sumN_scale_l Sdim inv_sN
    (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))).
  apply sumN_ext; intros t Ht.
  assert (Hext2 :
    sumN N (fun j => Phi s j * (Phi t j * c t)) =
    sumN N (fun j => (Phi s j * Phi t j) * c t)).
  { apply sumN_ext; intros j Hj; ring. }
  rewrite Hext2.
  rewrite (sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)).
  ring.
Qed.

Theorem v0028_step07_causal_saddle_reduction :
  forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (c_w c_pi : Vec),
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
  (forall s, (s < Sdim)%nat ->
    step07_Vproj N Sdim inv_sN Phi c_w s =
    step07_Kc N Sdim inv_sN Phi c_w s) /\
  (forall s, (s < Sdim)%nat ->
    step07_Vproj M Sdim inv_sM Psi c_pi s =
    step07_Kc M Sdim inv_sM Psi c_pi s).
Proof.
  intros N M Sdim KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
         yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi Psi c_w c_pi.
  repeat (match goal with |- _ /\ _ => split end).
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
        N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
        yD ytau Fw Fpi Fmu
        Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
        LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat) as Heq16.
    simpl in Heq16.
    destruct Heq16 as [_ [Hpair _]].
    exact Hpair.
  - intros s Hs.
    apply (step07_kernel_span_projection N Sdim inv_sN Phi c_w s).
  - intros s Hs.
    apply (step07_kernel_span_projection M Sdim inv_sM Psi c_pi s).
Qed.
