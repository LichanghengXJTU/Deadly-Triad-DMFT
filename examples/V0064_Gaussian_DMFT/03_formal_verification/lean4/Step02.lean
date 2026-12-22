import DMFTFoundations

noncomputable section

namespace V0064Cert

open DMFTFoundations

theorem v0064_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi sig_mu tau R_act xi : ℝ) (h_spi : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho Delta : ℝ) (eta_w eta_pi eta_f : ℝ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ)
    (hR : R_act = tau + sig_mu * xi) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ (sig_pi ^ 2 * force_pi sig_pi rho Delta R_act = rho * Delta * R_act)
    ∧ (R_act - tau = sig_mu * xi)
    ∧ (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
        (Real.sqrt (B : ℝ))⁻¹ * (eta_w / Real.sqrt (N : ℝ)))
    ∧ (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) =
        (Real.sqrt (B : ℝ))⁻¹ * (eta_pi / Real.sqrt (M : ℝ)))
    ∧ (Real.sqrt (B : ℝ) * (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) =
        (Real.sqrt (B : ℝ))⁻¹ * (eta_f / Real.sqrt (M : ℝ))) := by
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNR)
  have hsM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMR)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    have hspi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 h_spi
    field_simp [hspi2] <;> ring
  · rw [hR]
    ring
  · set sB : ℝ := Real.sqrt (B : ℝ) with hsBdef
    have hBsq : sB ^ 2 = (B : ℝ) := by
      rw [hsBdef]
      exact Real.sq_sqrt (le_of_lt hBR)
    have hsB : sB ≠ 0 := by
      rw [hsBdef]
      exact ne_of_gt (Real.sqrt_pos.mpr hBR)
    have hsB2 : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB
    rw [← hBsq]
    field_simp [hsB, hsB2, hsN] <;> ring
  · set sB : ℝ := Real.sqrt (B : ℝ) with hsBdef
    have hBsq : sB ^ 2 = (B : ℝ) := by
      rw [hsBdef]
      exact Real.sq_sqrt (le_of_lt hBR)
    have hsB : sB ≠ 0 := by
      rw [hsBdef]
      exact ne_of_gt (Real.sqrt_pos.mpr hBR)
    have hsB2 : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB
    rw [← hBsq]
    field_simp [hsB, hsB2, hsM] <;> ring
  · set sB : ℝ := Real.sqrt (B : ℝ) with hsBdef
    have hBsq : sB ^ 2 = (B : ℝ) := by
      rw [hsBdef]
      exact Real.sq_sqrt (le_of_lt hBR)
    have hsB : sB ≠ 0 := by
      rw [hsBdef]
      exact ne_of_gt (Real.sqrt_pos.mpr hBR)
    have hsB2 : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB
    rw [← hBsq]
    field_simp [hsB, hsB2, hsM] <;> ring

end V0064Cert

end
