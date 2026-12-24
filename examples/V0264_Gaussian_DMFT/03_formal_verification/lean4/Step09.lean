import DMFTFoundations

noncomputable section
namespace V0264Cert
open DMFTFoundations

-- Sampling T, critic learned, actor learned. Finite algebra under the stated closure.
theorem Step09_action_mass :
  (∀ sp sm t r x : ℝ, 0 < sp → 0 < sm → 0 < r → r^2 = 2*sm^2-sp^2 →
    ((sm/sp)^2) * Real.exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * Real.exp (t^2/r^2)) * ((r/sp) * Real.exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) ∧
  (∀ sp sm t x : ℝ, 0 < sp → 0 < sm → 2*sm^2-sp^2 ≤ 0 →
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 ∧ 0 ≤ (sp^2-2*sm^2)/(2*sp^2)) := by
  constructor
  · intro sp sm t r x hp hm hr he
    have hx : x^2/2 - (t+sm*x)^2/sp^2 = t^2/r^2 + (-(((r/sp)*(x+2*sm*t/r^2))^2))/2 := by
      field_simp
      ring_nf
      simp only [show r^4 = (r^2)^2 by ring, show r^6 = (r^2)^3 by ring,
        show r^8 = (r^2)^4 by ring, he]
      ring
    have hk : (sm/sp)^2 = (sm^2/(sp*r)) * (r/sp) := by field_simp <;> ring
    rw [hx, Real.exp_add, hk]
    ring
  · intro sp sm t x hp hm h
    constructor
    · field_simp
      ring
    · exact div_nonneg (by linarith) (by positivity)

theorem Step09_gap_mass :
  (∀ sp sm m u r b x : ℝ, 0 < sp → 0 < sm → 0 < r → 0 < b → b^2 = r^2-2*u^2 →
    (sm^2/(sp*r)) * Real.exp (-(x^2)/2 + (m+u*x)^2/r^2) =
      ((sm^2/(sp*b)) * Real.exp (m^2/b^2)) * ((b/r) * Real.exp ((-(((b/r)*(x-2*m*u/b^2))^2))/2))) ∧
  (∀ r m u x : ℝ, 0 < r → r^2-2*u^2 ≤ 0 →
    -(x^2)/2 + (m+u*x)^2/r^2 = ((2*u^2-r^2)/(2*r^2))*x^2 + 2*m*u*x/r^2 + m^2/r^2 ∧ 0 ≤ (2*u^2-r^2)/(2*r^2)) := by
  constructor
  · intro sp sm m u r b x hp hm hr hb he
    have hx : -(x^2)/2 + (m+u*x)^2/r^2 = m^2/b^2 + (-(((b/r)*(x-2*m*u/b^2))^2))/2 := by
      field_simp
      ring_nf
      simp only [show b^4 = (b^2)^2 by ring, show b^6 = (b^2)^3 by ring,
        show b^8 = (b^2)^4 by ring, he]
      ring
    have hk : sm^2/(sp*r) = (sm^2/(sp*b)) * (b/r) := by field_simp <;> ring
    rw [hx, Real.exp_add, hk]
    ring
  · intro r m u x hr h
    constructor
    · field_simp
      ring
    · exact div_nonneg (by linarith) (by positivity)

set_option maxHeartbeats 1200000 in
theorem v0264_step09_tilted_gaussian_and_wick_moments :
  ((∀ sp sm t r x : ℝ, 0 < sp → 0 < sm → 0 < r → r^2 = 2*sm^2-sp^2 →
    ((sm/sp)^2) * Real.exp (x^2/2 - (t+sm*x)^2/sp^2) =
      ((sm^2/(sp*r)) * Real.exp (t^2/r^2)) * ((r/sp) * Real.exp ((-(((r/sp)*(x+2*sm*t/r^2))^2))/2))) ∧
  (∀ sp sm t x : ℝ, 0 < sp → 0 < sm → 2*sm^2-sp^2 ≤ 0 →
    x^2/2 - (t+sm*x)^2/sp^2 = ((sp^2-2*sm^2)/(2*sp^2))*x^2 - 2*sm*t*x/sp^2 - t^2/sp^2 ∧ 0 ≤ (sp^2-2*sm^2)/(2*sp^2))) ∧
  ((∀ sp sm m u r b x : ℝ, 0 < sp → 0 < sm → 0 < r → 0 < b → b^2 = r^2-2*u^2 →
    (sm^2/(sp*r)) * Real.exp (-(x^2)/2 + (m+u*x)^2/r^2) =
      ((sm^2/(sp*b)) * Real.exp (m^2/b^2)) * ((b/r) * Real.exp ((-(((b/r)*(x-2*m*u/b^2))^2))/2))) ∧
  (∀ r m u x : ℝ, 0 < r → r^2-2*u^2 ≤ 0 →
    -(x^2)/2 + (m+u*x)^2/r^2 = ((2*u^2-r^2)/(2*r^2))*x^2 + 2*m*u*x/r^2 + m^2/r^2 ∧ 0 ≤ (2*u^2-r^2)/(2*r^2))) ∧
    (∀ (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0) (hsmu : sig_mu ≠ 0),
      -(xi ^ 2) / 2 + (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
    -(1 / 2) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) ∧
    (∀ {Omega : Type} (SN : StdNormalMoments Omega) (sig_pi sig_mu tau : ℝ) (hsmu : sig_mu ≠ 0),
      let xi := fun w => -(tau / sig_mu) + (sig_pi / sig_mu) * SN.SN_Z w
    let R_act := fun w => tau + sig_mu * xi w
    (∀ w, R_act w = sig_pi * SN.SN_Z w) ∧
    SN.SN_E.E_val (fun _ => 1) = 1 ∧
    SN.SN_E.E_val R_act = 0 ∧
    SN.SN_E.E_val (fun w => (R_act w) ^ 2 - sig_pi ^ 2) = 0) ∧
    (∀ (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0),
      let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
     -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 = 34 / 25 ∧
     (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) / 2 = 17 / 25)) ∧
    (∀ {Omega : Type} (SN : StdNormalMoments Omega) (sig_pi sig_mu tau : ℝ)
    (hspi : 0 < sig_pi) (hh : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2),
      let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let xi := fun w => -(2 * sig_mu / h) * tau + (sig_pi / Real.sqrt h) * SN.SN_Z w
    let R_act := fun w => tau + sig_mu * xi w
    (∀ w, R_act w = -(sig_pi ^ 2 / h) * tau + (sig_mu * sig_pi / Real.sqrt h) * SN.SN_Z w) ∧
    SN.SN_E.E_val R_act = -(sig_pi ^ 2 / h) * tau ∧
    SN.SN_E.E_val (fun w => R_act w / sig_pi ^ 2) = -(tau / h) ∧
    SN.SN_E.E_val (fun w => (R_act w) ^ 2) =
      (sig_pi ^ 4 / h ^ 2) * tau ^ 2 + (sig_mu ^ 2 * sig_pi ^ 2) / h ∧
    SN.SN_E.E_val (fun w => (R_act w / sig_pi ^ 2) ^ 2) =
      tau ^ 2 / h ^ 2 + sig_mu ^ 2 / (sig_pi ^ 2 * h)) ∧
    (∀ (Cdd Cdt Ctt mD mtau h Delta tau : ℝ)
    (hdet : Cdd * Ctt - Cdt ^ 2 ≠ 0) (hh : h ≠ 0) (hden : h - 2 * Ctt ≠ 0),
      let detC := Cdd * Ctt - Cdt ^ 2
    let denom := h - 2 * Ctt
    let Ctt_til  := (h * Ctt) / denom
    let Cdt_til  := (h * Cdt) / denom
    let Cdd_til  := Cdd + (2 * Cdt ^ 2) / denom
    let detC_til := Cdd_til * Ctt_til - Cdt_til ^ 2
    let mtau_til := (h / denom) * mtau
    let mD_til   := mD + (2 * Cdt / denom) * mtau
    let uD := Delta - mD
    let ut := tau - mtau
    let uD_til := Delta - mD_til
    let ut_til := tau - mtau_til
    detC_til = (h / denom) * detC ∧
    (-(1 / (2 * detC)) * (Ctt * uD ^ 2 - 2 * Cdt * uD * ut + Cdd * ut ^ 2) + tau ^ 2 / h =
     -(1 / (2 * detC_til)) * (Ctt_til * uD_til ^ 2 - 2 * Cdt_til * uD_til * ut_til + Cdd_til * ut_til ^ 2)
     + mtau ^ 2 / denom)) ∧
    (∀ {Omega : Type} (B2 : BiStdNormal Omega) (mD mtau s_t a_d b_d : ℝ),
      let E := B2.BSN_E
    let Z1 := B2.BSN_Z1
    let Z2 := B2.BSN_Z2
    let tau   := fun w => mtau + s_t * Z1 w
    let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w
    let v_tau := s_t ^ 2
    let c_Dt  := a_d * s_t
    let v_D   := a_d ^ 2 + b_d ^ 2
    E.E_val Delta = mD ∧
    E.E_val tau = mtau ∧
    E.E_val (fun w => Delta w * tau w) = mD * mtau + c_Dt ∧
    E.E_val (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D ∧
    E.E_val (fun w => (Delta w) ^ 2 * tau w) = (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt ∧
    E.E_val (fun w => (Delta w) ^ 2 * (tau w) ^ 2) =
      (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2) ∧
    (∀ (vPi vMu covPM covMP sigPi sigMu : ℝ),
    (2 * sigMu ^ 2 - sigPi ^ 2) - 2 * (vPi + vMu - covPM - covMP) =
    2 * sigMu ^ 2 - sigPi ^ 2 - 2 * vPi - 2 * vMu + 2 * covPM + 2 * covMP) ∧
    (∀ (sigPi sigMu gap residual : ℝ),
    -(2 * sigMu ^ 2 - sigPi ^ 2) * (2 * sigMu ^ 2 * residual ^ 2 -
       sigPi ^ 2 * (residual - gap) ^ 2) =
    -((2 * sigMu ^ 2 - sigPi ^ 2) * residual + sigPi ^ 2 * gap) ^ 2 +
       2 * sigPi ^ 2 * sigMu ^ 2 * gap ^ 2) := by
  refine ⟨Step09_action_mass, Step09_gap_mass, ?_⟩
  exact ⟨eq20_action_exponent_p1_completion_of_squares,
    @eq21_action_p1_drift_and_score_identities,
    eq22_action_exponent_p2_completion_of_squares,
    @eq23_action_p2_polynomial_moments_exact,
    eq24_tilted_2d_gaussian_completion_of_squares,
    @eq25_wick_2d_gaussian_moments_1_to_4,
    by intros; ring,
    by intros; ring⟩
end V0264Cert
