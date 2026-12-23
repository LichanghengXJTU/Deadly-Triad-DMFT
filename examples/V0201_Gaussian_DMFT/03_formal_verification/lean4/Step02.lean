import DMFTFoundations

noncomputable section

namespace V0201Cert

open DMFTFoundations

theorem v0201_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hB : 0 < B)
    (gamma eta_w eta_pi sig_pi sig_mu rho Delta tau_val xi f_star : ℝ)
    (phi psi : ℕ → Vec) (w w_R : Vec)
    (s s_next j : ℕ)
    (F_w F_pi : ℕ → ℝ)
    (G : ℕ → ℕ → ℝ) (n b : ℕ) :
    ((dirac_eval n (fun n1 => dirac_eval b (fun b1 => G n1 b1)) = G n b) ∧
     (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j1 => w_R j1 - w j1) (phi s) +
          gamma * dot N w (phi s_next))) ∧
     ((f_star * force_pi sig_pi rho Delta (tau_val + sig_mu * xi)) * psi s j =
      ((f_star * rho * Delta * (tau_val + sig_mu * xi)) / (sig_pi ^ 2)) * psi s j) ∧
     ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * sumN B F_w =
      (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
        (((Real.sqrt (B : ℝ))⁻¹) * sumN B F_w)) ∧
     ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B F_pi =
      (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
        (((Real.sqrt (B : ℝ))⁻¹) * sumN B F_pi))) := by
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hsqrt_mul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt hB0
  have hsqrt_ne : Real.sqrt (B : ℝ) ≠ 0 := by
    intro h
    have hBzero : (B : ℝ) = 0 := by
      rw [← hsqrt_mul, h]
      norm_num
    linarith
  have hscale : ∀ (c S s0 : ℝ), s0 ≠ 0 → c * S = (s0 * c) * (s0⁻¹ * S) := by
    intro c S s0 hs
    have hsinv : s0 * s0⁻¹ = 1 := mul_inv_cancel₀ hs
    calc
      c * S = (s0 * s0⁻¹) * (c * S) := by
        rw [hsinv]
        ring
      _ = (s0 * c) * (s0⁻¹ * S) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination n (fun _ : ℕ => b) G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    ring
  · exact hscale (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
      (sumN B F_w) (Real.sqrt (B : ℝ)) hsqrt_ne
  · exact hscale (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
      (sumN B F_pi) (Real.sqrt (B : ℝ)) hsqrt_ne

end V0201Cert

end
