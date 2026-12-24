From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

(* Sampling I, critic learned, actor learned. Finite algebra under the stated closure. *)
Lemma Step09_action_mass :
  (forall sp sm t r x : R, 0 < sp -> 0 < sm -> 0 < r -> r^2 = 2*sm^2-sp^2 ->
    ((sm/sp)^2) * exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * exp (t^2/r^2)) * ((r/sp) * exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) /\
  (forall sp sm t x : R, 0 < sp -> 0 < sm -> 2*sm^2-sp^2 <= 0 ->
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 /\ 0 <= (sp^2-2*sm^2)/(2*sp^2)).
Proof.
  split.
  - intros sp sm t r x hp hm hr he.
    assert (hx : x^2/2 - (t+sm*x)^2/sp^2 = t^2/r^2 + (-(((r/sp)*(x+2*sm*t/r^2))^2))/2).
    { field_simplify_eq; try lra. replace (r^4) with ((r^2)^2) by ring. rewrite he; ring. }
    assert (hk : (sm/sp)^2 = (sm^2/(sp*r)) * (r/sp)) by (field; lra).
    rewrite hx, exp_plus, hk. ring.
  - intros sp sm t x hp hm h. split.
    + field; lra.
    + unfold Rdiv. apply Rmult_le_pos. nra. left. apply Rinv_0_lt_compat. nra.
Qed.

Lemma Step09_gap_mass :
  (forall sp sm m u r b x : R, 0 < sp -> 0 < sm -> 0 < r -> 0 < b -> b^2 = r^2-2*u^2 ->
    (sm^2/(sp*r)) * exp (-(x^2)/2 + (m+u*x)^2/r^2) =
      ((sm^2/(sp*b)) * exp (m^2/b^2)) * ((b/r) * exp ((-(((b/r)*(x-2*m*u/b^2))^2))/2))) /\
  (forall r m u x : R, 0 < r -> r^2-2*u^2 <= 0 ->
    -(x^2)/2 + (m+u*x)^2/r^2 = ((2*u^2-r^2)/(2*r^2))*x^2 + 2*m*u*x/r^2 + m^2/r^2 /\ 0 <= (2*u^2-r^2)/(2*r^2)).
Proof.
  split.
  - intros sp sm m u r b x hp hm hr hb he.
    assert (hx : -(x^2)/2 + (m+u*x)^2/r^2 = m^2/b^2 + (-(((b/r)*(x-2*m*u/b^2))^2))/2).
    { field_simplify_eq; try lra. replace (b^4) with ((b^2)^2) by ring. rewrite he; ring. }
    assert (hk : sm^2/(sp*r) = (sm^2/(sp*b)) * (b/r)) by (field; lra).
    rewrite hx, exp_plus, hk. ring.
  - intros r m u x hr h. split.
    + field; lra.
    + unfold Rdiv. apply Rmult_le_pos. nra. left. apply Rinv_0_lt_compat. nra.
Qed.

Theorem v0214_step09_tilted_gaussian_and_wick_moments :
  ((forall sp sm t r x : R, 0 < sp -> 0 < sm -> 0 < r -> r^2 = 2*sm^2-sp^2 ->
    ((sm/sp)^2) * exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * exp (t^2/r^2)) * ((r/sp) * exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) /\
  (forall sp sm t x : R, 0 < sp -> 0 < sm -> 2*sm^2-sp^2 <= 0 ->
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 /\ 0 <= (sp^2-2*sm^2)/(2*sp^2))) /\
  ((forall sp sm m u r b x : R, 0 < sp -> 0 < sm -> 0 < r -> 0 < b -> b^2 = r^2-2*u^2 ->
    (sm^2/(sp*r)) * exp (-(x^2)/2 + (m+u*x)^2/r^2) =
      ((sm^2/(sp*b)) * exp (m^2/b^2)) * ((b/r) * exp ((-(((b/r)*(x-2*m*u/b^2))^2))/2))) /\
  (forall r m u x : R, 0 < r -> r^2-2*u^2 <= 0 ->
    -(x^2)/2 + (m+u*x)^2/r^2 = ((2*u^2-r^2)/(2*r^2))*x^2 + 2*m*u*x/r^2 + m^2/r^2 /\ 0 <= (2*u^2-r^2)/(2*r^2))) /\
    (forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 -> sig_mu <> 0 ->
  - (xi^2) / 2 + (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + (xi^2) / 2) =
  - (1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu))^2) /\
    (forall {Omega : Type} (SN : StdNormalMoments Omega)
  (sig_pi sig_mu tau : R),
    sig_mu <> 0 ->
  let xi := fun w => - (tau / sig_mu) + (sig_pi / sig_mu) * SN_Z Omega SN w in
  let R_act := fun w => tau + sig_mu * xi w in
  (forall w, R_act w = sig_pi * SN_Z Omega SN w) /\
  E_val Omega (SN_E Omega SN) (fun _ => 1) = 1 /\
  E_val Omega (SN_E Omega SN) R_act = 0 /\
  E_val Omega (SN_E Omega SN) (fun w => (R_act w)^2 - sig_pi^2) = 0) /\
    (forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 ->
  let h := 2 * sig_mu^2 - sig_pi^2 in
  h <> 0 ->
  (- (xi^2) / 2 + 2 * (- ((tau + sig_mu * xi)^2) / (2 * sig_pi^2) + (xi^2) / 2) =
   - (h / (2 * sig_pi^2)) * (xi + (2 * sig_mu / h) * tau)^2 + (tau^2) / h)
  /\

  (2 * 1^2 - (4 / 5)^2 = 34 / 25 /\ (2 * 1^2 - (4 / 5)^2) / 2 = 17 / 25)) /\
    (forall {Omega : Type} (SN : StdNormalMoments Omega)
  (sig_pi sig_mu tau : R),
    0 < sig_pi ->
  let h := 2 * sig_mu^2 - sig_pi^2 in
  0 < h ->
  let xi := fun w => - (2 * sig_mu / h) * tau + (sig_pi / sqrt h) * SN_Z Omega SN w in
  let R_act := fun w => tau + sig_mu * xi w in
  (forall w, R_act w = - (sig_pi^2 / h) * tau + (sig_mu * sig_pi / sqrt h) * SN_Z Omega SN w) /\
  E_val Omega (SN_E Omega SN) R_act = - (sig_pi^2 / h) * tau /\
  E_val Omega (SN_E Omega SN) (fun w => R_act w / (sig_pi^2)) = - (tau / h) /\
  E_val Omega (SN_E Omega SN) (fun w => (R_act w)^2) =
    (sig_pi^4 / (h^2)) * (tau^2) + (sig_mu^2 * sig_pi^2) / h /\
  E_val Omega (SN_E Omega SN) (fun w => (R_act w / (sig_pi^2))^2) =
    (tau^2) / (h^2) + (sig_mu^2) / (sig_pi^2 * h)) /\
    (forall (Cdd Cdt Ctt mD mtau h Delta tau : R),
    let detC := Cdd * Ctt - Cdt^2 in
  let denom := h - 2 * Ctt in
  detC <> 0 -> h <> 0 -> denom <> 0 ->
  let Ctt_til  := (h * Ctt) / denom in
  let Cdt_til  := (h * Cdt) / denom in
  let Cdd_til  := Cdd + (2 * Cdt^2) / denom in
  let detC_til := Cdd_til * Ctt_til - Cdt_til^2 in
  let mtau_til := (h / denom) * mtau in
  let mD_til   := mD + (2 * Cdt / denom) * mtau in
  let uD := Delta - mD in
  let ut := tau - mtau in
  let uD_til := Delta - mD_til in
  let ut_til := tau - mtau_til in
  detC_til = (h / denom) * detC /\
  (- (1 / (2 * detC)) * (Ctt * uD^2 - 2 * Cdt * uD * ut + Cdd * ut^2) + (tau^2) / h =
   - (1 / (2 * detC_til)) * (Ctt_til * uD_til^2 - 2 * Cdt_til * uD_til * ut_til + Cdd_til * ut_til^2)
   + (mtau^2) / denom)) /\
    (forall {Omega : Type} (B2 : BiStdNormal Omega)
  (mD mtau s_t a_d b_d : R),
    let E := BSN_E Omega B2 in
  let Z1 := BSN_Z1 Omega B2 in
  let Z2 := BSN_Z2 Omega B2 in
  let tau   := fun w => mtau + s_t * Z1 w in
  let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
  let v_tau := s_t^2 in
  let c_Dt  := a_d * s_t in
  let v_D   := a_d^2 + b_d^2 in
  E_val Omega E Delta = mD /\
  E_val Omega E tau = mtau /\
  E_val Omega E (fun w => Delta w * tau w) = mD * mtau + c_Dt /\
  E_val Omega E (fun w => (Delta w)^2) = mD^2 + v_D /\
  E_val Omega E (fun w => (Delta w)^2 * tau w) = (mD^2 + v_D) * mtau + 2 * mD * c_Dt /\
  E_val Omega E (fun w => (Delta w)^2 * (tau w)^2) =
    (mD^2 + v_D) * (mtau^2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt^2) /\
    (forall (vPi vMu covPM covMP sigPi sigMu : R),
    (2 * sigMu ^ 2 - sigPi ^ 2) - 2 * (vPi + vMu - covPM - covMP) =
    2 * sigMu ^ 2 - sigPi ^ 2 - 2 * vPi - 2 * vMu + 2 * covPM + 2 * covMP) /\
    (forall (sigPi sigMu gap residual : R),
    -(2 * sigMu ^ 2 - sigPi ^ 2) * (2 * sigMu ^ 2 * residual ^ 2 -
       sigPi ^ 2 * (residual - gap) ^ 2) =
    -((2 * sigMu ^ 2 - sigPi ^ 2) * residual + sigPi ^ 2 * gap) ^ 2 +
       2 * sigPi ^ 2 * sigMu ^ 2 * gap ^ 2).
Proof.
  split. { exact Step09_action_mass. }
  split. { exact Step09_gap_mass. }
  split. { exact eq20_action_exponent_p1_completion_of_squares. }
  split. { exact @eq21_action_p1_drift_and_score_identities. }
  split. { exact eq22_action_exponent_p2_completion_of_squares. }
  split. { exact @eq23_action_p2_polynomial_moments_exact. }
  split. { exact eq24_tilted_2d_gaussian_completion_of_squares. }
  split. { exact @eq25_wick_2d_gaussian_moments_1_to_4. }
  split. { intros; ring. }
  intros; ring.
Qed.
