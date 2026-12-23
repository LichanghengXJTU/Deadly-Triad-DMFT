From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition step07_v0262_matvec (S : nat) (K : Mat) (c : Vec) (s : nat) : R :=
  sumN S (fun t : nat => K s t * c t).

Definition step07_v0262_charge_to_field (S : nat) (Phi : Mat) (inv_sN : R) (c : Vec) : Vec :=
  fun j : nat => inv_sN * sumN S (fun t : nat => Phi t j * c t).

Definition step07_v0262_kernel_eval (N S : nat) (Phi : Mat) (inv_sN : R) (c : Vec) (s : nat) : R :=
  inv_sN * dot N (step07_v0262_charge_to_field S Phi inv_sN c) (fun j : nat => Phi s j).

Lemma step07_v0262_kernel_span_one :
  forall (N S : nat) (Phi : Mat) (inv_sN : R) (c : Vec) (s : nat),
    step07_v0262_kernel_eval N S Phi inv_sN c s =
    step07_v0262_matvec S (gram_from_Phi N (inv_sN * inv_sN) Phi) c s.
Proof.
  intros N S Phi inv_sN c s.
  unfold step07_v0262_kernel_eval, step07_v0262_matvec,
         gram_from_Phi, dot, step07_v0262_charge_to_field.
  rewrite <- sumN_scale_l.
  transitivity (sumN N (fun j : nat =>
    sumN S (fun t : nat =>
      (inv_sN * inv_sN) * ((Phi t j * c t) * Phi s j)))).
  { apply sumN_ext; intros j Hj.
    rewrite <- sumN_scale_l.
    rewrite <- sumN_scale_r.
    rewrite <- sumN_scale_l.
    apply sumN_ext; intros t Ht; ring. }
  rewrite (sumN_comm N S (fun j t : nat =>
    (inv_sN * inv_sN) * ((Phi t j * c t) * Phi s j))).
  apply sumN_ext; intros t Ht.
  rewrite sumN_scale_l.
  transitivity ((inv_sN * inv_sN) *
    sumN N (fun j : nat => (Phi s j * Phi t j) * c t)).
  { apply Rmult_eq_compat_l.
    apply sumN_ext; intros j Hj; ring. }
  rewrite sumN_scale_r.
  ring.
Qed.

Theorem v0262_step07_causal_saddle_reduction :
  forall (N M S : nat) (KB : KernelBlocks)
    (B_r inv_N inv_M sinvN sinvM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param4)
    (Phi Psi : Mat)
    (c_w c_pi c_mu c_eta : Vec),
    sinvN * sinvN = inv_N ->
    sinvM * sinvM = inv_M ->
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (forall s : nat,
      step07_v0262_kernel_eval N S Phi sinvN c_w s =
      step07_v0262_matvec S (gram_from_Phi N inv_N Phi) c_w s) /\
    (forall s : nat,
      step07_v0262_kernel_eval M S Psi sinvM c_pi s =
      step07_v0262_matvec S (gram_from_Phi M inv_M Psi) c_pi s) /\
    (forall s : nat,
      step07_v0262_kernel_eval M S Psi sinvM c_mu s =
      step07_v0262_matvec S (gram_from_Phi M inv_M Psi) c_mu s) /\
    (forall s : nat,
      step07_v0262_kernel_eval M S Psi sinvM c_eta s =
      step07_v0262_matvec S (gram_from_Phi M inv_M Psi) c_eta s).
Proof.
  intros N M S KB B_r inv_N inv_M sinvN sinvM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
         Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
         LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat Phi Psi c_w c_pi c_mu c_eta
         HsinvN HsinvM.
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - pose proof (eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_N inv_M gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R
      (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
      (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat))) as H16.
    cbv zeta in H16.
    destruct H16 as [_ [Hpair _]].
    exact Hpair.
  - intros s.
    rewrite <- HsinvN.
    apply step07_v0262_kernel_span_one.
  - intros s.
    rewrite <- HsinvM.
    apply step07_v0262_kernel_span_one.
  - intros s.
    rewrite <- HsinvM.
    apply step07_v0262_kernel_span_one.
  - intros s.
    rewrite <- HsinvM.
    apply step07_v0262_kernel_span_one.
Qed.
