From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Definition Step05_bilin (B : nat) (f g : nat -> R) (K : nat -> nat -> R) : R :=
  sumN B (fun b => sumN B (fun bp => f b * g bp * K b bp)).

Lemma Step05_bilin_scale_l :
  forall (B : nat) (a : R) (f g : nat -> R) (K : nat -> nat -> R),
    Step05_bilin B (fun b => a * f b) g K = a * Step05_bilin B f g K.
Proof.
  intros B a f g K.
  unfold Step05_bilin.
  rewrite <- (sumN_scale_l B a
    (fun b => sumN B (fun bp => f b * g bp * K b bp))).
  apply sumN_ext; intros b Hb.
  rewrite <- (sumN_scale_l B a (fun bp => f b * g bp * K b bp)).
  apply sumN_ext; intros bp Hbp.
  ring.
Qed.

Lemma Step05_bilin_scale_r :
  forall (B : nat) (a : R) (f g : nat -> R) (K : nat -> nat -> R),
    Step05_bilin B f (fun b => a * g b) K = a * Step05_bilin B f g K.
Proof.
  intros B a f g K.
  unfold Step05_bilin.
  rewrite <- (sumN_scale_l B a
    (fun b => sumN B (fun bp => f b * g bp * K b bp))).
  apply sumN_ext; intros b Hb.
  rewrite <- (sumN_scale_l B a (fun bp => f b * g bp * K b bp)).
  apply sumN_ext; intros bp Hbp.
  ring.
Qed.

Definition Step05_qbatch
    (B : nat) (f g : nat -> R)
    (Kww Kwpi Kpiw Kpp : nat -> nat -> R)
    (kc ka : R) : R :=
  Step05_bilin B (fun b => kc * f b) (fun b => kc * f b) Kww
  + Step05_bilin B (fun b => kc * f b) (fun b => ka * g b) Kwpi
  + Step05_bilin B (fun b => ka * g b) (fun b => kc * f b) Kpiw
  + Step05_bilin B (fun b => ka * g b) (fun b => ka * g b) Kpp.

Definition Step05_qbatch_scaled
    (B : nat) (f g : nat -> R)
    (Kww Kwpi Kpiw Kpp : nat -> nat -> R)
    (kc ka : R) : R :=
  kc ^ 2 * Step05_bilin B f f Kww
  + (kc * ka) * Step05_bilin B f g Kwpi
  + (kc * ka) * Step05_bilin B g f Kpiw
  + ka ^ 2 * Step05_bilin B g g Kpp.

Lemma Step05_sumN_quad_scale :
  forall (B : nat) (f g : nat -> R)
         (Kww Kwpi Kpiw Kpp : nat -> nat -> R) (kc ka : R),
    Step05_qbatch B f g Kww Kwpi Kpiw Kpp kc ka =
    Step05_qbatch_scaled B f g Kww Kwpi Kpiw Kpp kc ka.
Proof.
  intros B f g Kww Kwpi Kpiw Kpp kc ka.
  unfold Step05_qbatch, Step05_qbatch_scaled.
  repeat rewrite Step05_bilin_scale_l.
  repeat rewrite Step05_bilin_scale_r.
  ring.
Qed.

Theorem v0044_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (f g : nat -> R)
    (Kww Kwpi Kpiw Kpp : nat -> nat -> R) (kc ka : R),
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X)
       - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
       - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
      + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
         - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
         - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
         - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
         - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
         - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
         - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
         - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
         - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
         - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
         - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\
    (Step05_qbatch B f g Kww Kwpi Kpiw Kpp kc ka =
     Step05_qbatch_scaled B f g Kww Kwpi Kpiw Kpp kc ka).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
         B f g Kww Kwpi Kpiw Kpp kc ka.
  split.
  - exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - exact (Step05_sumN_quad_scale B f g Kww Kwpi Kpiw Kpp kc ka).
Qed.
