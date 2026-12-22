From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.

Open Scope R_scope.

Theorem v0077_step09_tilted_gaussian_and_wick_moments :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R),
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    forall (Omega : Type) (B2 : BiStdNormal Omega)
           (mD mtau s_t a_d b_d : R),
      let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
      let pi_val  := gauss_pdf m_pi sig_pi a in
      let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
      let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
      let E := BSN_E Omega B2 in
      let Z1 := BSN_Z1 Omega B2 in
      let Z2 := BSN_Z2 Omega B2 in
      let tau := fun w => mtau + s_t * Z1 w in
      let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
      let v_tau := s_t ^ 2 in
      let c_Dt := a_d * s_t in
      let v_D := a_d ^ 2 + b_d ^ 2 in
      (mu_val * rho_val = pi_val) /\
      (mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val) /\
      (1 / (1 - (1 / 4)) = 4 / 3) /\
      (E_val Omega E Delta = mD) /\
      (E_val Omega E tau = mtau) /\
      (E_val Omega E (fun w => Delta w * tau w) = mD * mtau + c_Dt) /\
      (E_val Omega E (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D) /\
      (E_val Omega E (fun w => (Delta w) ^ 2 * tau w) =
         (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt) /\
      (E_val Omega E (fun w => (Delta w) ^ 2 * (tau w) ^ 2) =
         (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) +
         4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a
         Heps_pos Heps_lt Hs_pi Hs_mu0
         Omega B2 mD mtau s_t a_d b_d.
  pose proof
    (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
       eps m_pi m_mu0 sig_pi sig_mu0 a
       Heps_pos Heps_lt Hs_pi Hs_mu0) as H43.
  pose proof
    (eq25_wick_2d_gaussian_moments_1_to_4
       (Omega := Omega) B2 mD mtau s_t a_d b_d) as H25.
  simpl in H43.
  simpl in H25.
  destruct H43 as [Hrho [Hbound [Hquarter [Hmu_ratio Hmu_sq]]]].
  destruct H25 as [HmD [Hmtau [Hcross [Hd2 [Hd2tau Hd2tau2]]]]].
  simpl.
  repeat match goal with
  | |- _ /\ _ => split
  end.
  - exact Hmu_ratio.
  - exact Hmu_sq.
  - exact Hquarter.
  - exact HmD.
  - exact Hmtau.
  - exact Hcross.
  - exact Hd2.
  - exact Hd2tau.
  - exact Hd2tau2.
Qed.
