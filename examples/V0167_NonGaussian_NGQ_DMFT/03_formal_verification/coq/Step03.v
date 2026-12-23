From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record Step03_LocalData := Step03_mkLocalData {
  Step03_dhat : R;
  Step03_that : R;
  Step03_fhat : R;
  Step03_dres : R;
  Step03_rr : R;
  Step03_wphi : R;
  Step03_wphip : R;
  Step03_taures : R;
  Step03_bmterm : R;
  Step03_psidiff : R;
  Step03_fnext : R;
  Step03_inext : R;
  Step03_rho : R;
  Step03_ftr : R;
  Step03_hwphi : R;
  Step03_hthpi : R;
  Step03_ratio : R
}.

Definition Step03_drift (N : nat) (Xa Xb Xh : Param3) : R :=
  dot N (p_w Xh) (fun j => p_w Xb j - p_w Xa j) +
  dot N (p_pi Xh) (fun j => p_pi Xb j - p_pi Xa j) +
  dot N (p_mu Xh) (fun j => p_mu Xb j - p_mu Xa j).

Definition Step03_local_LHS (gamma cw cpi : R) (D : Step03_LocalData) : R :=
  Step03_dhat D *
    (Step03_dres D - Step03_rr D - gamma * Step03_wphip D + Step03_wphi D) +
  Step03_that D *
    (Step03_taures D - Step03_bmterm D - Step03_psidiff D) +
  Step03_fhat D *
    (Step03_fnext D - Step03_inext D -
     gamma * Step03_rho D * Step03_ftr D) -
  cw * Step03_ftr D * Step03_rho D * Step03_dres D * Step03_hwphi D -
  cpi * Step03_ftr D * Step03_rho D * Step03_dres D *
    Step03_ratio D * Step03_hthpi D.

Definition Step03_local_skin (gamma : R) (D : Step03_LocalData) : R :=
  Step03_dhat D * (Step03_dres D - Step03_rr D) +
  Step03_that D * (Step03_taures D - Step03_bmterm D) +
  Step03_fhat D *
    (Step03_fnext D - Step03_inext D -
     gamma * Step03_rho D * Step03_ftr D).

Definition Step03_local_feat (gamma cw cpi : R) (D : Step03_LocalData) : R :=
  (Step03_dhat D * Step03_wphi D -
   cw * Step03_ftr D * Step03_rho D * Step03_dres D * Step03_hwphi D) +
  (- gamma * Step03_dhat D * Step03_wphip D) +
  (- Step03_that D * Step03_psidiff D -
   cpi * Step03_ftr D * Step03_rho D * Step03_dres D *
     Step03_ratio D * Step03_hthpi D).

Theorem v0167_ngq_step03_fourier_trace_split :
  forall (N L Bbatch : nat) (gamma cw cpi : R)
         (X Xnext Xhat : nat -> Param3)
         (D : nat -> nat -> Step03_LocalData),
    sumN L
      (fun n =>
         Step03_drift N (X n) (Xnext n) (Xhat n) +
         sumN Bbatch
           (fun b => Step03_local_LHS gamma cw cpi (D n b))) =
    sumN L
      (fun n =>
         Step03_drift N (X n) (Xnext n) (Xhat n) +
         sumN Bbatch
           (fun b => Step03_local_skin gamma (D n b))) +
    sumN L
      (fun n =>
         sumN Bbatch
           (fun b => Step03_local_feat gamma cw cpi (D n b))).
Proof.
  intros N L Bbatch gamma cw cpi X Xnext Xhat D.
  rewrite <- sumN_plus.
  apply sumN_ext.
  intros n Hn.
  assert (Hinner :
    sumN Bbatch (fun b => Step03_local_LHS gamma cw cpi (D n b)) =
    sumN Bbatch (fun b => Step03_local_skin gamma (D n b)) +
    sumN Bbatch (fun b => Step03_local_feat gamma cw cpi (D n b))).
  { rewrite <- sumN_plus.
    apply sumN_ext.
    intros b Hb.
    unfold Step03_local_LHS, Step03_local_skin, Step03_local_feat.
    ring. }
  rewrite Hinner.
  ring.
Qed.
