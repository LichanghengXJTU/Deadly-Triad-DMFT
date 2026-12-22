From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0031_step09_tilted_gaussian_and_wick_moments :
  forall (sig_pi sig_mu tau xi : R),
  sig_pi <> 0 ->
  (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
  forall (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
  let h := 2 * sig_mu ^ 2 - sig_pi ^ 2 in
  let E := BSN_E Omega B2 in
  let Z1 := BSN_Z1 Omega B2 in
  let Z2 := BSN_Z2 Omega B2 in
  let tauW := fun w => mtau + s_t * Z1 w in
  let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
  let v_tau := s_t ^ 2 in
  let c_Dt := a_d * s_t in
  let v_D := a_d ^ 2 + b_d ^ 2 in
  (- (xi ^ 2) / 2 +
      2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2) =
   - (h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 +
     (tau ^ 2) / h) /\
  (E_val Omega E Delta = mD /\
   E_val Omega E tauW = mtau /\
   E_val Omega E (fun w => Delta w * tauW w) = mD * mtau + c_Dt /\
   E_val Omega E (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D /\
   E_val Omega E (fun w => (Delta w) ^ 2 * tauW w) =
     (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt /\
   E_val Omega E (fun w => (Delta w) ^ 2 * (tauW w) ^ 2) =
     (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) +
     4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2).
Proof.
  intros sig_pi sig_mu tau xi Hs Hh Omega B2 mD mtau s_t a_d b_d.
  cbv zeta.
  pose proof (eq22_action_exponent_p2_completion_of_squares
                sig_pi sig_mu tau xi Hs Hh) as H22all.
  cbv zeta in H22all.
  destruct H22all as [H22 _].
  pose proof (eq25_wick_2d_gaussian_moments_1_to_4
                B2 mD mtau s_t a_d b_d) as H25all.
  cbv zeta in H25all.
  destruct H25all as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat match goal with
         | |- _ /\ _ => split
         end.
  - exact H22.
  - exact H1.
  - exact H2.
  - exact H3.
  - exact H4.
  - exact H5.
  - exact H6.
Qed.
