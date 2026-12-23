From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0140_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    (- (xi ^ 2) / 2 +
       2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2) =
       - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
           (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
         (tau ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2)) /\
    (2 * 1 ^ 2 - (4 / 5) ^ 2 = 34 / 25) /\
    ((2 * 1 ^ 2 - (4 / 5) ^ 2) / 2 = 17 / 25) /\
    forall (Omega : Type) (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : R),
      let E := BSN_E Omega B2 in
      let Z1 := BSN_Z1 Omega B2 in
      let Z2 := BSN_Z2 Omega B2 in
      let tauw := fun w => mtau + s_t * Z1 w in
      let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
      let v_tau := s_t ^ 2 in
      let c_Dt := a_d * s_t in
      let v_D := a_d ^ 2 + b_d ^ 2 in
      E_val Omega E Delta = mD /\
      E_val Omega E tauw = mtau /\
      E_val Omega E (fun w => Delta w * tauw w) = mD * mtau + c_Dt /\
      E_val Omega E (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D /\
      E_val Omega E (fun w => (Delta w) ^ 2 * tauw w) =
        (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt /\
      E_val Omega E (fun w => (Delta w) ^ 2 * (tauw w) ^ 2) =
        (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) +
        4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2.
Proof.
  intros sig_pi sig_mu tau xi Hsig Hh.
  repeat match goal with |- _ /\ _ => split end.
  - exact (proj1 (eq22_action_exponent_p2_completion_of_squares
                    sig_pi sig_mu tau xi Hsig Hh)).
  - exact (proj1 (proj2 (eq22_action_exponent_p2_completion_of_squares
                    sig_pi sig_mu tau xi Hsig Hh))).
  - exact (proj2 (proj2 (eq22_action_exponent_p2_completion_of_squares
                    sig_pi sig_mu tau xi Hsig Hh))).
  - intros Omega B2 mD mtau s_t a_d b_d.
    exact (eq25_wick_2d_gaussian_moments_1_to_4
             (Omega := Omega) B2 mD mtau s_t a_d b_d).
Qed.
