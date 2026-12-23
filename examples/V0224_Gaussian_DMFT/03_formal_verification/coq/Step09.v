From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import
  Step01_03_MicroFGF_Dirac_Fourier
  Step04_06_GaussFeature_OP_MacroAction
  Step07_08_Saddle_Causality_HST
  Step09_10_TiltedWick_ClosedEvolution
  Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0224_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau0 xi : R)
         (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    ((- (xi ^ 2) / 2 +
        2 * (- ((tau0 + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2)
      )
      = - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau0) ^ 2 +
        (tau0 ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2)
    )
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) = mD)
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => mtau + s_t * BSN_Z1 Omega B2 w) = mtau)
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) *
                 (mtau + s_t * BSN_Z1 Omega B2 w)) =
       mD * mtau + a_d * s_t)
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2) =
       mD ^ 2 + (a_d ^ 2 + b_d ^ 2))
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2 *
                 (mtau + s_t * BSN_Z1 Omega B2 w)) =
       (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * mtau + 2 * mD * (a_d * s_t))
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2 *
                 (mtau + s_t * BSN_Z1 Omega B2 w) ^ 2) =
       (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
       4 * mD * mtau * (a_d * s_t) + 2 * ((a_d * s_t) ^ 2)).
Proof.
  intros sig_pi sig_mu tau0 xi Omega B2 mD mtau s_t a_d b_d Hpi Hh.
  destruct
    (eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau0 xi Hpi Hh)
    as [H22 _].
  pose proof
    (eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d)
    as H25.
  simpl in H25.
  destruct H25 as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat apply conj.
  - exact H22.
  - exact H1.
  - exact H2.
  - exact H3.
  - exact H4.
  - exact H5.
  - exact H6.
Qed.
