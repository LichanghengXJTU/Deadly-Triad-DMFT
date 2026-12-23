From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0176_step05_grouped_order_parameters
  (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3)
  (L : nat) (kc ka : R) (Gw Gp : nat -> R) :
  (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X)
       - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
       - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X))
    + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
       - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
       - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
       - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
       - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
       - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
    + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
       - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
       - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
       - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
       - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
       - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
  (sumN L (fun n : nat => (kc * Gw n + ka * Gp n) ^ 2) =
      kc ^ 2 * sumN L (fun n : nat => Gw n ^ 2) +
      2 * (kc * ka) * sumN L (fun n : nat => Gw n * Gp n) +
      ka ^ 2 * sumN L (fun n : nat => Gp n ^ 2)) /\
  (sumN L (fun n : nat =>
      (kc * dot N (p_w X) (p_w Xhat) + ka * dot M (p_pi X) (p_pi Xhat)) ^ 2) =
      kc ^ 2 * sumN L (fun n : nat => (dot N (p_w X) (p_w Xhat)) ^ 2) +
      2 * (kc * ka) * sumN L (fun n : nat => dot N (p_w X) (p_w Xhat) * dot M (p_pi X) (p_pi Xhat)) +
      ka ^ 2 * sumN L (fun n : nat => (dot M (p_pi X) (p_pi Xhat)) ^ 2)).
Proof.
  assert (Hbatch : forall (L0 : nat) (kc0 ka0 : R) (Gw0 Gp0 : nat -> R),
      sumN L0 (fun n : nat => (kc0 * Gw0 n + ka0 * Gp0 n) ^ 2) =
      kc0 ^ 2 * sumN L0 (fun n : nat => Gw0 n ^ 2) +
      2 * (kc0 * ka0) * sumN L0 (fun n : nat => Gw0 n * Gp0 n) +
      ka0 ^ 2 * sumN L0 (fun n : nat => Gp0 n ^ 2)).
  { intros L0 kc0 ka0 Gw0 Gp0.
    assert (Hpt : forall n : nat,
        (kc0 * Gw0 n + ka0 * Gp0 n) ^ 2 =
        kc0 ^ 2 * (Gw0 n ^ 2) + (2 * (kc0 * ka0)) * (Gw0 n * Gp0 n) + ka0 ^ 2 * (Gp0 n ^ 2))
      by (intro n; ring).
    rewrite (sumN_ext L0
      (fun n : nat => (kc0 * Gw0 n + ka0 * Gp0 n) ^ 2)
      (fun n : nat => kc0 ^ 2 * (Gw0 n ^ 2) + (2 * (kc0 * ka0)) * (Gw0 n * Gp0 n) + ka0 ^ 2 * (Gp0 n ^ 2))
      (fun n _ => Hpt n)).
    rewrite sumN_plus.
    rewrite sumN_plus.
    rewrite sumN_scale_l.
    rewrite sumN_scale_l.
    rewrite sumN_scale_l.
    ring. }
  repeat match goal with |- _ /\ _ => split end.
  - apply eq11_S_GA_grouped_by_order_parameters.
  - exact (Hbatch L kc ka Gw Gp).
  - exact (Hbatch L kc ka
      (fun _ : nat => dot N (p_w X) (p_w Xhat))
      (fun _ : nat => dot M (p_pi X) (p_pi Xhat))).
Qed.
