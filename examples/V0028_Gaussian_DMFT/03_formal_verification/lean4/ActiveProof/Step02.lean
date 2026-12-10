import DMFTFoundations

noncomputable section

namespace V0028Cert

open DMFTFoundations

theorem v0028_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma sigpi sigmu tau xi etaw etapi etamu : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℝ)
    (a m_pi_n m_mu_n dpi qmu k0 rho Delta phi_s psi_s i_sp f_s f_sp R cw cpi cmu : ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hsqrtN : Real.sqrt (N : ℝ) ≠ 0)
    (hsqrtM : Real.sqrt (M : ℝ) ≠ 0)
    (hqmu : qmu ≠ 0)
    (hsigpi : sigpi ≠ 0)
    (hcw : cw = etaw / ((B : ℝ) * Real.sqrt (N : ℝ)))
    (hcpi : cpi = etapi / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (hcmu : cmu = 0)
    (hetamu : etamu = 0)
    (hR1 : R = a - m_pi_n)
    (hR2 : a - m_pi_n = tau + sigmu * xi) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧
    ((B : ℝ) * Real.sqrt (N : ℝ) *
        (cw * (dpi / qmu) * rho * Delta * phi_s) =
      etaw * (dpi / qmu) * rho * Delta * phi_s)
    ∧
    ((B : ℝ) * Real.sqrt (M : ℝ) *
        (cpi * k0 * rho * Delta * (R / sigpi ^ 2) * psi_s) =
      etapi * k0 * rho * Delta * (R / sigpi ^ 2) * psi_s)
    ∧
    (cmu * k0 * rho * Delta * (R / sigpi ^ 2) * psi_s = 0)
    ∧
    (etamu * k0 * rho * Delta * (R / sigpi ^ 2) * psi_s = 0)
    ∧
    (R = tau + sigmu * xi)
    ∧
    (cw * ((B : ℝ) * Real.sqrt (N : ℝ)) = etaw)
    ∧
    (cpi * ((B : ℝ) * Real.sqrt (M : ℝ)) = etapi)
    ∧
    ((i_sp + gamma * rho * f_s - f_sp) = (i_sp - f_sp) + gamma * rho * f_s)
    ∧
    ((dpi / qmu) * qmu = dpi) := by
  have hBsqrtN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB hsqrtN
  have hBsqrtM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hsqrtM
  have hsigpi2 : sigpi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi
  constructor
  · -- nested Dirac elimination
    simpa [dirac_eval] using
      (eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ) t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
  constructor
  · -- temporal-difference residual decomposition
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · -- w-sector force factorization
    rw [hcw]
    field_simp [hB, hsqrtN, hBsqrtN, hqmu] <;> ring
  constructor
  · -- pi-sector force factorization
    rw [hcpi]
    field_simp [hB, hsqrtM, hBsqrtM, hsigpi, hsigpi2] <;> ring
  constructor
  · -- mu-sector force vanishes
    rw [hcmu]
    ring
  constructor
  · -- dual mu-sector source vanishes
    rw [hetamu]
    ring
  constructor
  · -- residual identity R = tau + sigma_mu xi
    exact hR1.trans hR2
  constructor
  · -- W coupling normalization
    rw [hcw]
    field_simp [hB, hsqrtN, hBsqrtN] <;> ring
  constructor
  · -- pi coupling normalization
    rw [hcpi]
    field_simp [hB, hsqrtM, hBsqrtM] <;> ring
  constructor
  · -- emphatic residual decomposition
    ring
  · -- f* normalization
    field_simp [hqmu] <;> ring

end V0028Cert
