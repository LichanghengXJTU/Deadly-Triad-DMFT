import DMFTFoundations

noncomputable section

namespace V0022Cert

open DMFTFoundations

theorem v0022_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hB : 0 < B)
    (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t0 : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℝ)
    (eta_w eta_pi kc : ℝ) (rho Delta R_act psi phi_w : ℝ)
    (sig_pi : ℝ) (a m_mu m_pi tau xi sigma_mu : ℝ)
    (h_a : a = m_mu + sigma_mu * xi)
    (h_tau : tau = m_mu - m_pi) :
    (dirac_eval t0
      (fun y1 => dirac_eval (f y1)
        (fun y2 => dirac_eval (g y1 y2) (fun y3 => H y1 y2 y3)))
      = H t0 (f t0) (g t0 (f t0))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (kc * rho * Delta * phi_w) =
      (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
        ((kc * rho * Delta * phi_w) / Real.sqrt (B : ℝ))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (psi * force_pi sig_pi rho Delta R_act) =
      (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
        ((psi * force_pi sig_pi rho Delta R_act) / Real.sqrt (B : ℝ))) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2)) ∧
    (a - m_pi = tau + sigma_mu * xi) := by
  have hdirac :
      dirac_eval t0
        (fun y1 => dirac_eval (f y1)
          (fun y2 => dirac_eval (g y1 y2) (fun y3 => H y1 y2 y3)))
        = H t0 (f t0) (g t0 (f t0)) := by
    calc
      dirac_eval t0
          (fun y1 => dirac_eval (f y1)
            (fun y2 => dirac_eval (g y1 y2) (fun y3 => H y1 y2 y3)))
          = dirac_eval (g t0 (f t0)) (fun y3 => H t0 (f t0) y3) :=
            eq06_dirac_embedding_elimination t0 f
              (fun y1 y2 => dirac_eval (g y1 y2) (fun y3 => H y1 y2 y3))
      _ = H t0 (f t0) (g t0 (f t0)) := rfl
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) :=
    eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hBnonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hBmul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt hBnonneg
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hsqrtB_ne : Real.sqrt (B : ℝ) ≠ 0 := by
    intro hzero
    have hBzero : (B : ℝ) = 0 := by
      rw [← hBmul, hzero]
      ring
    linarith
  have hw :
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (kc * rho * Delta * phi_w) =
        (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
          ((kc * rho * Delta * phi_w) / Real.sqrt (B : ℝ)) := by
    let cw : ℝ := eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))
    let Aggw : ℝ := kc * rho * Delta * phi_w
    change cw * Aggw = (Real.sqrt (B : ℝ) * cw) * (Aggw / Real.sqrt (B : ℝ))
    symm
    calc
      (Real.sqrt (B : ℝ) * cw) * (Aggw / Real.sqrt (B : ℝ))
          = (Real.sqrt (B : ℝ) * cw) * (Aggw * (Real.sqrt (B : ℝ))⁻¹) := by
              rw [div_eq_mul_inv]
      _ = (Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ))⁻¹) * (cw * Aggw) := by ring
      _ = 1 * (cw * Aggw) := by rw [mul_inv_cancel₀ hsqrtB_ne]
      _ = cw * Aggw := by ring
  have hpi :
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (psi * force_pi sig_pi rho Delta R_act) =
        (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
          ((psi * force_pi sig_pi rho Delta R_act) / Real.sqrt (B : ℝ)) := by
    let cpi : ℝ := eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))
    let Aggpi : ℝ := psi * force_pi sig_pi rho Delta R_act
    change cpi * Aggpi = (Real.sqrt (B : ℝ) * cpi) * (Aggpi / Real.sqrt (B : ℝ))
    symm
    calc
      (Real.sqrt (B : ℝ) * cpi) * (Aggpi / Real.sqrt (B : ℝ))
          = (Real.sqrt (B : ℝ) * cpi) * (Aggpi * (Real.sqrt (B : ℝ))⁻¹) := by
              rw [div_eq_mul_inv]
      _ = (Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ))⁻¹) * (cpi * Aggpi) := by ring
      _ = 1 * (cpi * Aggpi) := by rw [mul_inv_cancel₀ hsqrtB_ne]
      _ = cpi * Aggpi := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hdirac
  · exact htd
  · exact hw
  · exact hpi
  · rfl
  · rw [h_a, h_tau]
    ring

end V0022Cert
