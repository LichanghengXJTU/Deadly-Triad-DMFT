From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0083_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
         (cw yD inv_sN gamma cpi cmu ytau inv_sM kc ka Gw Gpi : R)
         (Bsz : nat) (qww qwpi qpp : nat -> R)
         (w_R : Vec) (X Xhat : Param3),
    (S_GA_expanded_RHS N M KB cw (kc * Gw) yD inv_sN gamma cpi (ka * Gpi) cmu 0 ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X)
        - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
        - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X))
       + (- (cw * (kc * Gw)) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
          - (cw * (kc * Gw)) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
          - (cpi * (ka * Gpi)) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
          - (cpi * (ka * Gpi)) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
          - (cmu * 0) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
          - (cmu * 0) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
       + (- (1 / 2) * cw ^ 2 * ((kc * Gw) * (kc * Gw)) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
          - (1 / 2) * cpi ^ 2 * ((ka * Gpi) * (ka * Gpi)) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
          - (1 / 2) * cmu ^ 2 * (0 * 0) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
          - cw * cpi * ((kc * Gw) * (ka * Gpi)) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
          - cw * cmu * ((kc * Gw) * 0) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
          - cpi * cmu * ((ka * Gpi) * 0) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\ (sumN Bsz (fun b => (kc * Gw) * (kc * Gw) * qww b) =
        (kc * kc) * sumN Bsz (fun b => Gw * Gw * qww b))
    /\ (sumN Bsz (fun b => (kc * Gw) * (ka * Gpi) * qwpi b) =
        (kc * ka) * sumN Bsz (fun b => Gw * Gpi * qwpi b))
    /\ (sumN Bsz (fun b => (ka * Gpi) * (ka * Gpi) * qpp b) =
        (ka * ka) * sumN Bsz (fun b => Gpi * Gpi * qpp b)).
Proof.
  intros N M KB cw yD inv_sN gamma cpi cmu ytau inv_sM kc ka Gw Gpi Bsz qww qwpi qpp w_R X Xhat.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw (kc * Gw) yD inv_sN gamma cpi (ka * Gpi) cmu 0 ytau inv_sM w_R X Xhat).
  - rewrite <- (sumN_scale_l Bsz (kc * kc) (fun b => Gw * Gw * qww b)).
    apply sumN_ext. intros b Hb. ring.
  - rewrite <- (sumN_scale_l Bsz (kc * ka) (fun b => Gw * Gpi * qwpi b)).
    apply sumN_ext. intros b Hb. ring.
  - rewrite <- (sumN_scale_l Bsz (ka * ka) (fun b => Gpi * Gpi * qpp b)).
    apply sumN_ext. intros b Hb. ring.
Qed.
