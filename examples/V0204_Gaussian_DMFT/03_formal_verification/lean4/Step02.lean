import DMFTFoundations

noncomputable section

namespace V0204Cert

open DMFTFoundations

theorem v0204_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eta_pi sig_pi sig_mu rho Delta tau xi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        force_pi sig_pi rho Delta (tau + sig_mu * xi) =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (rho * Delta * tau / sig_pi ^ 2) +
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (rho * Delta * (sig_mu * xi) / sig_pi ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    have hnum :
        rho * Delta * (tau + sig_mu * xi) =
          rho * Delta * tau + rho * Delta * (sig_mu * xi) := by
      ring
    rw [hnum, add_div, mul_add]

end V0204Cert
