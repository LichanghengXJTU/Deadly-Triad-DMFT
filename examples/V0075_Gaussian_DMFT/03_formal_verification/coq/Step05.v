From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0075_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (kc ka inv_B2 : R)
    (Kww Kwpi Kppi : nat -> nat -> R)
    (gw gpi : nat -> R),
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
    (inv_B2 * sumN B (fun b => sumN B (fun b' => Kww b b' * (kc * gw b) * (kc * gw b'))) =
      kc ^ 2 * (inv_B2 * sumN B (fun b => sumN B (fun b' => Kww b b' * gw b * gw b'))))
    /\
    (inv_B2 * sumN B (fun b => sumN B (fun b' => Kwpi b b' * (kc * gw b) * (ka * gpi b'))) =
      (kc * ka) * (inv_B2 * sumN B (fun b => sumN B (fun b' => Kwpi b b' * gw b * gpi b'))))
    /\
    (inv_B2 * sumN B (fun b => sumN B (fun b' => Kppi b b' * (ka * gpi b) * (ka * gpi b'))) =
      ka ^ 2 * (inv_B2 * sumN B (fun b => sumN B (fun b' => Kppi b b' * gpi b * gpi b')))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat B kc ka inv_B2 Kww Kwpi Kppi gw gpi.
  split.
  {
    exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  }
  split.
  {
    assert (Hww : forall b : nat,
      sumN B (fun b' : nat => Kww b b' * (kc * gw b) * (kc * gw b')) =
      kc ^ 2 * sumN B (fun b' : nat => Kww b b' * gw b * gw b')).
    {
      intro b.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros b' Hb'.
      ring.
    }
    rewrite (sumN_ext B
      (fun b : nat => sumN B (fun b' : nat => Kww b b' * (kc * gw b) * (kc * gw b')))
      (fun b : nat => kc ^ 2 * sumN B (fun b' : nat => Kww b b' * gw b * gw b'))
      (fun b Hb => Hww b)).
    rewrite sumN_scale_l.
    ring.
  }
  split.
  {
    assert (Hwpi : forall b : nat,
      sumN B (fun b' : nat => Kwpi b b' * (kc * gw b) * (ka * gpi b')) =
      (kc * ka) * sumN B (fun b' : nat => Kwpi b b' * gw b * gpi b')).
    {
      intro b.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros b' Hb'.
      ring.
    }
    rewrite (sumN_ext B
      (fun b : nat => sumN B (fun b' : nat => Kwpi b b' * (kc * gw b) * (ka * gpi b')))
      (fun b : nat => (kc * ka) * sumN B (fun b' : nat => Kwpi b b' * gw b * gpi b'))
      (fun b Hb => Hwpi b)).
    rewrite sumN_scale_l.
    ring.
  }
  {
    assert (Hppi : forall b : nat,
      sumN B (fun b' : nat => Kppi b b' * (ka * gpi b) * (ka * gpi b')) =
      ka ^ 2 * sumN B (fun b' : nat => Kppi b b' * gpi b * gpi b')).
    {
      intro b.
      rewrite <- sumN_scale_l.
      apply sumN_ext.
      intros b' Hb'.
      ring.
    }
    rewrite (sumN_ext B
      (fun b : nat => sumN B (fun b' : nat => Kppi b b' * (ka * gpi b) * (ka * gpi b')))
      (fun b : nat => ka ^ 2 * sumN B (fun b' : nat => Kppi b b' * gpi b * gpi b'))
      (fun b Hb => Hppi b)).
    rewrite sumN_scale_l.
    ring.
  }
Qed.
