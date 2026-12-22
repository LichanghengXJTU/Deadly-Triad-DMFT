import DMFTFoundations

noncomputable section

namespace V0109Cert

open DMFTFoundations

theorem v0109_step02_dirac_embedding_and_td_decomp
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ)
    (N M B : ℕ) (gamma : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho Delta R_act sig_pi eta_w eta_pi k0 phib psib a m_pi : ℝ)
    (hRres : R_act = a - m_pi)
    (hB : 0 < B) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ (k0 * psib * force_pi sig_pi rho Delta R_act =
        k0 * rho * Delta * R_act * (1 / sig_pi ^ 2) * psib)
    ∧ ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          ((B : ℝ) * rho * Delta * phib) =
        (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
          (((B : ℝ) * rho * Delta * phib) / Real.sqrt (B : ℝ)))
    ∧ ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((B : ℝ) * k0 * psib * force_pi sig_pi rho Delta R_act) =
        (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
          (((B : ℝ) * k0 * psib * force_pi sig_pi rho Delta R_act) / Real.sqrt (B : ℝ)))
    ∧ (R_act + m_pi = a) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBsq_ne : Real.sqrt (B : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hBpos)
  have hcancelB : ∀ x y : ℝ,
      (Real.sqrt (B : ℝ) * x) * (y / Real.sqrt (B : ℝ)) = x * y := by
    intro x y
    field_simp [hBsq_ne]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    rw [one_div, div_eq_mul_inv]
    ring
  · exact (hcancelB (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
        ((B : ℝ) * rho * Delta * phib)).symm
  · exact (hcancelB (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
        ((B : ℝ) * k0 * psib * force_pi sig_pi rho Delta R_act)).symm
  · rw [hRres]
    ring

end V0109Cert
