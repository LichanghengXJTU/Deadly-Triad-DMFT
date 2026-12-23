From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0242_step05_grouped_order_parameters :
  forall (n m : nat) (kb : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (x xhat : Param3)
    (batch : nat) (kc ka Gw Gpi : nat -> R),
    (S_GA_expanded_RHS n m kb cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R x xhat =
       (- (1 / 2) * yD^2 * h_DD n kb (inv_sN^2) gamma w_R (p_w x) - yD * ytau * h_Dtau n m kb (inv_sN * inv_sM) gamma w_R (p_w x) (p_pi x) (p_mu x) - (1 / 2) * ytau^2 * h_tautau m kb (inv_sM^2) (p_pi x) (p_mu x))
     + (- (cw * Fw) * yD * r_wD n kb inv_sN gamma w_R (p_w x) (p_w xhat) - (cw * Fw) * ytau * r_wtau n m kb inv_sM (p_w xhat) (p_pi x) (p_mu x)
        - (cpi * Fpi) * yD * r_piD n m kb inv_sN gamma w_R (p_w x) (p_pi xhat) - (cpi * Fpi) * ytau * r_pitau m kb inv_sM (p_pi x) (p_mu x) (p_pi xhat)
        - (cmu * Fmu) * yD * r_muD n m kb inv_sN gamma w_R (p_w x) (p_mu xhat) - (cmu * Fmu) * ytau * r_mutau m kb inv_sM (p_pi x) (p_mu x) (p_mu xhat))
     + (- (1 / 2) * cw^2 * (Fw * Fw) * blin n n (mat_pp kb) (p_w xhat) (p_w xhat) - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin m m (mat_ss kb) (p_pi xhat) (p_pi xhat) - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin m m (mat_ss kb) (p_mu xhat) (p_mu xhat)
        - cw * cpi * (Fw * Fpi) * blin n m (mat_ppsi kb) (p_w xhat) (p_pi xhat) - cw * cmu * (Fw * Fmu) * blin n m (mat_ppsi kb) (p_w xhat) (p_mu xhat) - cpi * cmu * (Fpi * Fmu) * blin m m (mat_ss kb) (p_pi xhat) (p_mu xhat)))
    /\
    (sumN batch (fun b : nat => (kc b * Gw b + ka b * Gpi b) * (kc b * Gw b + ka b * Gpi b)) =
       sumN batch (fun b : nat => kc b * kc b * Gw b * Gw b) +
       sumN batch (fun b : nat => 2 * kc b * ka b * Gw b * Gpi b) +
       sumN batch (fun b : nat => ka b * ka b * Gpi b * Gpi b)).
Proof.
  intros n m kb cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R x xhat batch kc ka Gw Gpi.
  repeat match goal with
         |- _ /\ _ => split
         end.
  - apply eq11_S_GA_grouped_by_order_parameters.
  - assert (Hsq :
      sumN batch (fun b : nat => (kc b * Gw b + ka b * Gpi b) * (kc b * Gw b + ka b * Gpi b)) =
      sumN batch (fun b : nat =>
        (kc b * kc b * Gw b * Gw b + 2 * kc b * ka b * Gw b * Gpi b) +
        ka b * ka b * Gpi b * Gpi b)).
    { apply sumN_ext. intros b Hb. ring. }
    rewrite Hsq.
    rewrite sumN_plus.
    rewrite sumN_plus.
    reflexivity.
Qed.
