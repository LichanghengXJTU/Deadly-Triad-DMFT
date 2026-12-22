From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0011_step05_grouped_order_parameters :
  forall (N M nb : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (kc ka Gw Gpi q_ww q_wp q_pp : R)
    (wh thh xh gw_arr gpi_arr : Vec),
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
  /\ (dot N (fun j : nat => kc * Gw * wh j)
           (fun j : nat => kc * Gw * wh j) =
      kc * kc * Gw * Gw * dot N wh wh)
  /\ (dot M (fun j : nat => ka * Gpi * thh j)
           (fun j : nat => ka * Gpi * thh j) =
      ka * ka * Gpi * Gpi * dot M thh thh)
  /\ (dot N (fun j : nat => kc * Gw * wh j)
           (fun j : nat => ka * Gpi * xh j) =
      kc * ka * Gw * Gpi * dot N wh xh)
  /\ (sumN nb (fun b : nat =>
         q_ww * (kc * gw_arr b) * (kc * gw_arr b) +
         2 * q_wp * (kc * gw_arr b) * (ka * gpi_arr b) +
         q_pp * (ka * gpi_arr b) * (ka * gpi_arr b)) =
      sumN nb (fun b : nat =>
         kc * kc * q_ww * (gw_arr b * gw_arr b) +
         2 * (kc * ka) * q_wp * (gw_arr b * gpi_arr b) +
         ka * ka * q_pp * (gpi_arr b * gpi_arr b))).
Proof.
  intros N M nb KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
         w_R X Xhat kc ka Gw Gpi q_ww q_wp q_pp wh thh xh gw_arr gpi_arr.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
             w_R X Xhat).
  - unfold dot; cbn.
    rewrite <- (sumN_scale_l N (kc * kc * Gw * Gw)
                  (fun j : nat => wh j * wh j)).
    apply sumN_ext; intros j Hj; ring.
  - unfold dot; cbn.
    rewrite <- (sumN_scale_l M (ka * ka * Gpi * Gpi)
                  (fun j : nat => thh j * thh j)).
    apply sumN_ext; intros j Hj; ring.
  - unfold dot; cbn.
    rewrite <- (sumN_scale_l N (kc * ka * Gw * Gpi)
                  (fun j : nat => wh j * xh j)).
    apply sumN_ext; intros j Hj; ring.
  - apply sumN_ext; intros b Hb; ring.
Qed.
