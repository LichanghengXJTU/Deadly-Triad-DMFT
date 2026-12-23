From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0216_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi : R),
  sig_pi <> 0 ->
  (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
  forall (Omega : Type) (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : R),
  let E := BSN_E Omega B2 in
  let Z1 := BSN_Z1 Omega B2 in
  let Z2 := BSN_Z2 Omega B2 in
  let tau_f := fun w : Omega => mtau + s_t * Z1 w in
  let Delta := fun w : Omega => mD + a_d * Z1 w + b_d * Z2 w in
  let v_tau := s_t ^ 2 in
  let c_Dt := a_d * s_t in
  let v_D := a_d ^ 2 + b_d ^ 2 in
  (-(xi ^ 2) / 2 + 2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
    -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
      (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
    tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) /\
  E_val Omega E Delta = mD /\
  E_val Omega E tau_f = mtau /\
  E_val Omega E (fun w : Omega => Delta w * tau_f w) = mD * mtau + c_Dt /\
  E_val Omega E (fun w : Omega => (Delta w) ^ 2) = mD ^ 2 + v_D /\
  E_val Omega E (fun w : Omega => (Delta w) ^ 2 * tau_f w) =
    (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt /\
  E_val Omega E (fun w : Omega => (Delta w) ^ 2 * (tau_f w) ^ 2) =
    (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2.
Proof.
  intros sig_pi sig_mu tau xi Hsig Hh Omega B2 mD mtau s_t a_d b_d.
  cbv zeta.
  assert (H22 := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi Hsig Hh).
  cbv zeta in H22.
  destruct H22 as [Hcomp _].
  assert (H25 := eq25_wick_2d_gaussian_moments_1_to_4 (Omega := Omega) B2 mD mtau s_t a_d b_d).
  cbv zeta in H25.
  destruct H25 as [Hw1 [Hw2 [Hw3 [Hw4 [Hw5 Hw6]]]]].
  repeat match goal with |- _ /\ _ => split end.
  - exact Hcomp.
  - exact Hw1.
  - exact Hw2.
  - exact Hw3.
  - exact Hw4.
  - exact Hw5.
  - exact Hw6.
Qed.
