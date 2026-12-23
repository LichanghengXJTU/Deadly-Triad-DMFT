From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0184_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw aFw yD inv_sN gamma cpi aFpi cmu aFmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (kc ka qw qwp qp : R) (Gw Gpi : Vec),
    (let inv_N := inv_sN ^ 2 in
     let inv_M := inv_sM ^ 2 in
     let inv_sNM := inv_sN * inv_sM in
     let w := p_w X in
     let th_pi := p_pi X in
     let th_mu := p_mu X in
     let what := p_w Xhat in
     let thhat_pi := p_pi Xhat in
     let thhat_mu := p_mu Xhat in
     S_GA_expanded_RHS N M KB cw aFw yD inv_sN gamma cpi aFpi cmu aFmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD ^ 2 * h_DD N KB inv_N gamma w_R w
        - yD * ytau * h_Dtau N M KB inv_sNM gamma w_R w th_pi th_mu
        - (1 / 2) * ytau ^ 2 * h_tautau M KB inv_M th_pi th_mu)
       + (- (cw * aFw) * yD * r_wD N KB inv_sN gamma w_R w what
          - (cw * aFw) * ytau * r_wtau N M KB inv_sM what th_pi th_mu
          - (cpi * aFpi) * yD * r_piD N M KB inv_sN gamma w_R w thhat_pi
          - (cpi * aFpi) * ytau * r_pitau M KB inv_sM th_pi th_mu thhat_pi
          - (cmu * aFmu) * yD * r_muD N M KB inv_sN gamma w_R w thhat_mu
          - (cmu * aFmu) * ytau * r_mutau M KB inv_sM th_pi th_mu thhat_mu)
       + (- (1 / 2) * cw ^ 2 * (aFw * aFw) * blin N N (mat_pp KB) what what
          - (1 / 2) * cpi ^ 2 * (aFpi * aFpi) * blin M M (mat_ss KB) thhat_pi thhat_pi
          - (1 / 2) * cmu ^ 2 * (aFmu * aFmu) * blin M M (mat_ss KB) thhat_mu thhat_mu
          - cw * cpi * (aFw * aFpi) * blin N M (mat_ppsi KB) what thhat_pi
          - cw * cmu * (aFw * aFmu) * blin N M (mat_ppsi KB) what thhat_mu
          - cpi * cmu * (aFpi * aFmu) * blin M M (mat_ss KB) thhat_pi thhat_mu))
    /\
    sumN B (fun b =>
      qw * (kc * Gw b)^2
      + 2 * qwp * (kc * Gw b) * (ka * Gpi b)
      + qp * (ka * Gpi b)^2) =
    sumN B (fun b =>
      (qw * kc^2) * (Gw b * Gw b)
      + 2 * (qwp * (kc * ka)) * (Gw b * Gpi b)
      + (qp * ka^2) * (Gpi b * Gpi b)).
Proof.
  intros N M KB cw aFw yD inv_sN gamma cpi aFpi cmu aFmu ytau inv_sM w_R X Xhat B kc ka qw qwp qp Gw Gpi.
  repeat match goal with |- _ /\ _ => split end.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw aFw yD inv_sN gamma cpi aFpi cmu aFmu ytau inv_sM w_R X Xhat).
  - apply sumN_ext.
    intros b Hb.
    ring.
Qed.
