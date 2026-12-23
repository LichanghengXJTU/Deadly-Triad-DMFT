import DMFTFoundations

noncomputable section

namespace V0134Cert

open DMFTFoundations

def Step02_mu_value (M : ℕ) (psi : Vec) (n : ℕ) (theta : Param3)
    (eta_mu b_mu : ℝ) : ℝ :=
  (Real.sqrt (M : ℝ))⁻¹ * dot M theta.p_mu psi + (1 - eta_mu) ^ n * b_mu

def Step02_pi_value (M : ℕ) (psi : Vec) (theta : Param3) : ℝ :=
  (Real.sqrt (M : ℝ))⁻¹ * dot M theta.p_pi psi

def Step02_tau_value (M : ℕ) (psi : Vec) (n : ℕ) (theta : Param3)
    (eta_mu b_mu : ℝ) : ℝ :=
  Step02_mu_value M psi n theta eta_mu b_mu - Step02_pi_value M psi theta

def Step02_R_value (M : ℕ) (psi : Vec) (theta : Param3) (a : ℝ) : ℝ :=
  a - Step02_pi_value M psi theta

def Step02_delta_value (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (wR : Vec)
    (theta : Param3) (s s' : ℕ) : ℝ :=
  proj_V N phi wR s + gamma * proj_V N phi theta.p_w s' -
    proj_V N phi theta.p_w s

def Step02_constraints (N M : ℕ) (gamma eta_mu b_mu : ℝ)
    (phi : ℕ → Vec) (psi : Vec) (wR : Vec) (s_next : ℕ)
    (y : ℕ × Param3) : ℝ × ℝ :=
  (Step02_delta_value N gamma phi wR y.2 y.1 s_next,
   Step02_tau_value M psi y.1 y.2 eta_mu b_mu)

def Step02_c (B K : ℕ) (eta : ℝ) : ℝ :=
  eta / ((B : ℝ) * Real.sqrt (K : ℝ))

theorem v0134_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma eta_w eta_pi eta_mu sig_pi b_mu a rho k0 : ℝ)
    (hsig : sig_pi ≠ 0)
    (phi : ℕ → Vec) (psi : Vec) (wR : Vec) (theta : Param3)
    (s s' : ℕ) :
    (dirac_eval (s, theta)
      (fun y1 => dirac_eval
        (Step02_constraints N M gamma eta_mu b_mu phi psi wR s' y1)
        (fun y2 => y2.1 + y2.2))
      = Step02_delta_value N gamma phi wR theta s s'
        + Step02_tau_value M psi s theta eta_mu b_mu)
    ∧
    (Step02_delta_value N gamma phi wR theta s s'
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => wR j - theta.p_w j) (phi s)
            + gamma * dot N theta.p_w (phi s')))
    ∧
    ((B : ℝ) * Step02_c B N eta_w = eta_w / Real.sqrt (N : ℝ))
    ∧
    ((B : ℝ) * Step02_c B M eta_pi = eta_pi / Real.sqrt (M : ℝ))
    ∧
    (Step02_tau_value M psi s theta eta_mu b_mu
      = (Real.sqrt (M : ℝ))⁻¹ *
          dot M (fun j => theta.p_mu j - theta.p_pi j) psi
        + (1 - eta_mu) ^ s * b_mu)
    ∧
    (Step02_R_value M psi theta a - Step02_tau_value M psi s theta eta_mu b_mu
      = a - Step02_mu_value M psi s theta eta_mu b_mu)
    ∧
    (sig_pi ^ 2 * (k0 * force_pi sig_pi rho
        (Step02_delta_value N gamma phi wR theta s s')
        (Step02_R_value M psi theta a))
      = k0 * rho * Step02_delta_value N gamma phi wR theta s s' *
          Step02_R_value M psi theta a) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hscale : ∀ (K : ℕ) (eta : ℝ), Real.sqrt (K : ℝ) ≠ 0 →
      (B : ℝ) * Step02_c B K eta = eta / Real.sqrt (K : ℝ) := by
    intro K eta hSne
    have hBinv : (B : ℝ) * (B : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hBne
    calc
      (B : ℝ) * Step02_c B K eta
          = (B : ℝ) * (eta * ((B : ℝ) * Real.sqrt (K : ℝ))⁻¹) := by
              simp [Step02_c, div_eq_mul_inv]
      _ = (B : ℝ) * (eta * ((Real.sqrt (K : ℝ))⁻¹ * (B : ℝ)⁻¹)) := by
              rw [mul_inv_rev]
      _ = eta * ((B : ℝ) * (B : ℝ)⁻¹) * (Real.sqrt (K : ℝ))⁻¹ := by
              ring
      _ = eta * 1 * (Real.sqrt (K : ℝ))⁻¹ := by
              rw [hBinv]
      _ = eta / Real.sqrt (K : ℝ) := by
              rw [div_eq_mul_inv]
              ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdirac := eq06_dirac_embedding_elimination (s, theta)
      (Step02_constraints N M gamma eta_mu b_mu phi psi wR s')
      (fun _ (y2 : ℝ × ℝ) => y2.1 + y2.2)
    simpa [Step02_constraints, Step02_delta_value, Step02_tau_value,
      Step02_mu_value, Step02_pi_value] using hdirac
  · simpa [Step02_delta_value] using
      (eq03_v0001_td_residual_decomp N gamma phi theta.p_w wR s s')
  · exact hscale N eta_w hsqrtN_ne
  · exact hscale M eta_pi hsqrtM_ne
  · dsimp [Step02_tau_value, Step02_mu_value, Step02_pi_value]
    rw [dot_sub_l M theta.p_mu theta.p_pi psi]
    ring
  · dsimp [Step02_R_value, Step02_tau_value]
    ring
  · have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    have hsig2inv : sig_pi ^ 2 * (sig_pi ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hsig2
    calc
      sig_pi ^ 2 * (k0 * force_pi sig_pi rho
          (Step02_delta_value N gamma phi wR theta s s')
          (Step02_R_value M psi theta a))
          = sig_pi ^ 2 *
              (k0 * (rho * Step02_delta_value N gamma phi wR theta s s' *
                  Step02_R_value M psi theta a * (sig_pi ^ 2)⁻¹)) := by
                simp [force_pi, div_eq_mul_inv]
      _ = (sig_pi ^ 2 * (sig_pi ^ 2)⁻¹) *
            (k0 * rho * Step02_delta_value N gamma phi wR theta s s' *
              Step02_R_value M psi theta a) := by
              ring
      _ = k0 * rho * Step02_delta_value N gamma phi wR theta s s' *
            Step02_R_value M psi theta a := by
              rw [hsig2inv, one_mul]

end V0134Cert
