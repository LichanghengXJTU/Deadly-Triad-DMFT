From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0087_step09_tilted_gaussian_and_wick_moments :
  forall (eps m_pi m_mu0 sig_pi sig_mu0 a : R),
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    forall (Omega : Type) (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : R),
      (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
         rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
       gauss_pdf m_pi sig_pi a) /\
      (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
         (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) <=
       (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a) /\
      (1 / (1 - (1 / 4)) = 4 / 3) /\
      (E_val Omega (BSN_E Omega B2)
         (fun w => mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) = mD /\
       E_val Omega (BSN_E Omega B2)
         (fun w => mtau + s_t * BSN_Z1 Omega B2 w) = mtau /\
       E_val Omega (BSN_E Omega B2)
         (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) *
                   (mtau + s_t * BSN_Z1 Omega B2 w)) =
         mD * mtau + a_d * s_t /\
       E_val Omega (BSN_E Omega B2)
         (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2) =
         mD ^ 2 + (a_d ^ 2 + b_d ^ 2) /\
       E_val Omega (BSN_E Omega B2)
         (fun w => ((mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2) *
                   (mtau + s_t * BSN_Z1 Omega B2 w)) =
         (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * mtau + 2 * mD * (a_d * s_t) /\
       E_val Omega (BSN_E Omega B2)
         (fun w => ((mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2) *
                   ((mtau + s_t * BSN_Z1 Omega B2 w) ^ 2)) =
         (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
         4 * mD * mtau * (a_d * s_t) +
         2 * (a_d * s_t) ^ 2).
Proof.
  intros eps m_pi m_mu0 sig_pi sig_mu0 a Heps0 Heps1 Hspi Hmu0.
  intros Omega B2 mD mtau s_t a_d b_d.
  pose proof
    (eq43_behavior_B_mixture_importance_ratio_and_tight_bound
       eps m_pi m_mu0 sig_pi sig_mu0 a Heps0 Heps1 Hspi Hmu0) as H43.
  cbv zeta in H43.
  destruct H43 as [Hrho [Hpos [Htight Hmass]]].
  destruct Hmass as [Hmeq Hmbound].
  split.
  - exact Hmeq.
  - split.
    + exact Hmbound.
    + split.
      * exact Htight.
      * exact
          (eq25_wick_2d_gaussian_moments_1_to_4
             B2 mD mtau s_t a_d b_d).
Qed.
