From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0012_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    forall {Omega : Type} (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : R),
    ( - (xi ^ 2) / 2 +
        2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2) =
      - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
        (tau ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2)) /\
    ( E_val Omega (BSN_E Omega B2)
        (fun w : Omega => mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) = mD /\
      E_val Omega (BSN_E Omega B2)
        (fun w : Omega => mtau + s_t * BSN_Z1 Omega B2 w) = mtau /\
      E_val Omega (BSN_E Omega B2)
        (fun w : Omega =>
           (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) *
           (mtau + s_t * BSN_Z1 Omega B2 w)) =
        mD * mtau + a_d * s_t /\
      E_val Omega (BSN_E Omega B2)
        (fun w : Omega =>
           (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2) =
        mD ^ 2 + (a_d ^ 2 + b_d ^ 2) /\
      E_val Omega (BSN_E Omega B2)
        (fun w : Omega =>
           (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2 *
           (mtau + s_t * BSN_Z1 Omega B2 w)) =
        (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * mtau + 2 * mD * (a_d * s_t) /\
      E_val Omega (BSN_E Omega B2)
        (fun w : Omega =>
           (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2 *
           (mtau + s_t * BSN_Z1 Omega B2 w) ^ 2) =
        (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
        4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2).
Proof.
  intros sig_pi sig_mu tau xi Hsig Hh Omega B2 mD mtau s_t a_d b_d.
  split.
  - pose proof (eq22_action_exponent_p2_completion_of_squares
                  sig_pi sig_mu tau xi Hsig) as H22all.
    cbn zeta in H22all.
    destruct (H22all Hh) as [H22 _].
    exact H22.
  - pose proof (@eq25_wick_2d_gaussian_moments_1_to_4
                  Omega B2 mD mtau s_t a_d b_d) as H25.
    cbn zeta in H25.
    destruct H25 as [H_D [H_tau [H_Dt [H_D2 [H_D2t H_D2t2]]]]].
    repeat split; assumption.
Qed.
