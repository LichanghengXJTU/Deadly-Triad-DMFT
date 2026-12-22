From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step05_sumN_quadratic_scaling :
  forall (n : nat) (K : nat -> nat -> R) (Gw Gp : nat -> R) (kcv kav : R),
    sumN n (fun i =>
      sumN n (fun j =>
        K i j * ((kcv * Gw i) * (kcv * Gw j) +
                 (kav * Gp i) * (kav * Gp j) +
                 2 * (kcv * Gw i) * (kav * Gp j))))
    =
    kcv ^ 2 * sumN n (fun i => sumN n (fun j => K i j * Gw i * Gw j))
    + kav ^ 2 * sumN n (fun i => sumN n (fun j => K i j * Gp i * Gp j))
    + 2 * kcv * kav * sumN n (fun i => sumN n (fun j => K i j * Gw i * Gp j)).
Proof.
  intros n K Gw Gp kcv kav.
  assert (Hinner : forall i,
    sumN n (fun j =>
      K i j * ((kcv * Gw i) * (kcv * Gw j) +
               (kav * Gp i) * (kav * Gp j) +
               2 * (kcv * Gw i) * (kav * Gp j)))
    = kcv ^ 2 * sumN n (fun j => K i j * Gw i * Gw j)
      + kav ^ 2 * sumN n (fun j => K i j * Gp i * Gp j)
      + 2 * kcv * kav * sumN n (fun j => K i j * Gw i * Gp j)).
  { intros i.
    transitivity
      (sumN n (fun j =>
         kcv ^ 2 * (K i j * Gw i * Gw j)
         + kav ^ 2 * (K i j * Gp i * Gp j)
         + 2 * kcv * kav * (K i j * Gw i * Gp j))).
    - apply sumN_ext. intros j Hj. ring.
    - rewrite sumN_plus.
      rewrite sumN_plus.
      rewrite (sumN_scale_l n (kcv ^ 2) (fun j => K i j * Gw i * Gw j)).
      rewrite (sumN_scale_l n (kav ^ 2) (fun j => K i j * Gp i * Gp j)).
      rewrite (sumN_scale_l n (2 * kcv * kav) (fun j => K i j * Gw i * Gp j)).
      ring.
  }
  transitivity
    (sumN n (fun i =>
       kcv ^ 2 * sumN n (fun j => K i j * Gw i * Gw j)
       + kav ^ 2 * sumN n (fun j => K i j * Gp i * Gp j)
       + 2 * kcv * kav * sumN n (fun j => K i j * Gw i * Gp j))).
  - apply sumN_ext. intros i Hi. apply Hinner.
  - rewrite sumN_plus.
    rewrite sumN_plus.
    rewrite (sumN_scale_l n (kcv ^ 2) (fun i => sumN n (fun j => K i j * Gw i * Gw j))).
    rewrite (sumN_scale_l n (kav ^ 2) (fun i => sumN n (fun j => K i j * Gp i * Gp j))).
    rewrite (sumN_scale_l n (2 * kcv * kav) (fun i => sumN n (fun j => K i j * Gw i * Gp j))).
    ring.
Qed.

Definition step05_eq38_conclusion
  (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : R) : Prop :=
  let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
  let h_w := eta_w * kc_v * rho * delta in
  let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
  let h_eta := eta_f * eps_f in
  and
    (h_eta^2 = (eta_f^2) * ((i_sp - f_sp)^2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma^2) * (rho^2) * (f_s^2)))
    (and
       (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho^2) * delta * f_s))
       (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho^2) * delta * R_act * f_s))).

Theorem v0063_step05_grouped_order_parameters :
  forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : R)
    (Kb : nat -> nat -> R) (Gw Gp : nat -> R),
  sig_pi2 <> 0 ->
  and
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
    (and
       (sumN M (fun i =>
          sumN M (fun j =>
            Kb i j * ((kc_v * Gw i) * (kc_v * Gw j) +
                      (ka_v * Gp i) * (ka_v * Gp j) +
                      2 * (kc_v * Gw i) * (ka_v * Gp j))))
        =
        kc_v ^ 2 * sumN M (fun i => sumN M (fun j => Kb i j * Gw i * Gw j))
        + ka_v ^ 2 * sumN M (fun i => sumN M (fun j => Kb i j * Gp i * Gp j))
        + 2 * kc_v * ka_v * sumN M (fun i => sumN M (fun j => Kb i j * Gw i * Gp j)))
       (step05_eq38_conclusion eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma)).
Proof.
  intros N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
         eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp Kb Gw Gp Hsig.
  split.
  - exact (eq11_S_GA_grouped_by_order_parameters N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat).
  - split.
    + exact (step05_sumN_quadratic_scaling M Kb Gw Gp kc_v ka_v).
    + unfold step05_eq38_conclusion.
      exact (eq38_learned_4sector_coupled_second_moment_expansion eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma Hsig).
Qed.
