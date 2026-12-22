From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step05_dot_quadratic :
  forall (N : nat) (A B : R) (u v : Vec),
    dot N (fun j => A * u j + B * v j) (fun j => A * u j + B * v j) =
    A * A * dot N u u + 2 * A * B * dot N u v + B * B * dot N v v.
Proof.
  intros N A B u v.
  unfold dot.
  assert (Hext :
    sumN N (fun j => (A * u j + B * v j) * (A * u j + B * v j)) =
    sumN N (fun j => A * A * (u j * u j) + (2 * A * B) * (u j * v j) + B * B * (v j * v j))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hext.
  rewrite sumN_plus.
  rewrite sumN_plus.
  repeat rewrite sumN_scale_l.
  ring.
Qed.

Lemma Step05_batch_sumN_quadratic :
  forall (N Q : nat) (cw cpi : R)
    (kc ka Gw Gp : nat -> R) (sw sp : nat -> Vec),
    sumN Q (fun b =>
      dot N
        (fun j => (cw * kc b * Gw b) * sw b j + (cpi * ka b * Gp b) * sp b j)
        (fun j => (cw * kc b * Gw b) * sw b j + (cpi * ka b * Gp b) * sp b j)) =
    (cw * cw) * sumN Q (fun b => (kc b) * (kc b) * (Gw b) * (Gw b) * dot N (sw b) (sw b)) +
    (2 * cw * cpi) * sumN Q (fun b => kc b * ka b * Gw b * Gp b * dot N (sw b) (sp b)) +
    (cpi * cpi) * sumN Q (fun b => (ka b) * (ka b) * (Gp b) * (Gp b) * dot N (sp b) (sp b)).
Proof.
  intros N Q cw cpi kc ka Gw Gp sw sp.
  assert (Hext :
    sumN Q (fun b =>
      dot N
        (fun j => (cw * kc b * Gw b) * sw b j + (cpi * ka b * Gp b) * sp b j)
        (fun j => (cw * kc b * Gw b) * sw b j + (cpi * ka b * Gp b) * sp b j)) =
    sumN Q (fun b =>
      (cw * cw) * ((kc b) * (kc b) * (Gw b) * (Gw b) * dot N (sw b) (sw b)) +
      (2 * cw * cpi) * (kc b * ka b * Gw b * Gp b * dot N (sw b) (sp b)) +
      (cpi * cpi) * ((ka b) * (ka b) * (Gp b) * (Gp b) * dot N (sp b) (sp b)))).
  { apply sumN_ext. intros b Hb.
    rewrite (Step05_dot_quadratic N (cw * kc b * Gw b) (cpi * ka b * Gp b) (sw b) (sp b)).
    ring. }
  rewrite Hext.
  rewrite sumN_plus.
  rewrite sumN_plus.
  repeat rewrite sumN_scale_l.
  ring.
Qed.

Theorem v0007_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (Q : nat) (kc ka Gw Gp : nat -> R) (sw sp : nat -> Vec),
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
    (sumN Q (fun b =>
      dot N
        (fun j => (cw * kc b * Gw b) * sw b j + (cpi * ka b * Gp b) * sp b j)
        (fun j => (cw * kc b * Gw b) * sw b j + (cpi * ka b * Gp b) * sp b j)) =
    (cw * cw) * sumN Q (fun b => (kc b) * (kc b) * (Gw b) * (Gw b) * dot N (sw b) (sw b)) +
    (2 * cw * cpi) * sumN Q (fun b => kc b * ka b * Gw b * Gp b * dot N (sw b) (sp b)) +
    (cpi * cpi) * sumN Q (fun b => (ka b) * (ka b) * (Gp b) * (Gp b) * dot N (sp b) (sp b))).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat Q kc ka Gw Gp sw sp.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - exact (Step05_batch_sumN_quadratic N Q cw cpi kc ka Gw Gp sw sp).
Qed.
