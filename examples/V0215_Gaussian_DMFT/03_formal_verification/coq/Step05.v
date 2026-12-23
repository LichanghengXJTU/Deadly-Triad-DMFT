From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0215_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (kc ka : R) (f_w f_pi : nat -> R),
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
  (sumN B (fun b : nat => (kc * f_w b + ka * f_pi b) * (kc * f_w b + ka * f_pi b)) =
      kc^2 * sumN B (fun b : nat => f_w b * f_w b)
    + 2 * (kc * ka) * sumN B (fun b : nat => f_w b * f_pi b)
    + ka^2 * sumN B (fun b : nat => f_pi b * f_pi b)).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat B kc ka f_w f_pi.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters
             N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - assert (Hpt : forall b : nat,
        (kc * f_w b + ka * f_pi b) * (kc * f_w b + ka * f_pi b) =
        kc^2 * (f_w b * f_w b)
        + (2 * (kc * ka)) * (f_w b * f_pi b)
        + ka^2 * (f_pi b * f_pi b)) by (intro b; ring).
    rewrite (sumN_ext B
      (fun b : nat => (kc * f_w b + ka * f_pi b) * (kc * f_w b + ka * f_pi b))
      (fun b : nat => kc^2 * (f_w b * f_w b)
                    + (2 * (kc * ka)) * (f_w b * f_pi b)
                    + ka^2 * (f_pi b * f_pi b))
      (fun b _ => Hpt b)).
    rewrite sumN_plus.
    rewrite sumN_plus.
    repeat rewrite sumN_scale_l.
    ring.
Qed.
