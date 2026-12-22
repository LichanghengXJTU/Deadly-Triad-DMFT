import DMFTFoundations

noncomputable section

namespace V0016Cert

open DMFTFoundations

theorem v0016_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hB : 0 < B) (hM : 0 < M)
    (sig_pi gamma rho Delta R_act eta_pi c_pi : ℝ)
    (hc_pi : c_pi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (phi psi : ℕ → Vec)
    (P : Param4) (w_R eta_next : Vec)
    (s s_next : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next - proj_V N phi P.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p4_w j) (phi s) +
          gamma * dot N P.p4_w (phi s_next))) ∧
    (c_pi * (B : ℝ) * force_pi sig_pi rho Delta R_act =
      (eta_pi / Real.sqrt (M : ℝ)) * force_pi sig_pi rho Delta R_act) ∧
    (proj_V M psi eta_next s_next - proj_V M psi P.p4_aux s_next =
      (Real.sqrt (M : ℝ))⁻¹ *
        dot M (fun j => eta_next j - P.p4_aux j) (psi s_next)) := by
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s s_next
  · rw [hc_pi]
    have hfactor : ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹ * (B : ℝ) =
        (Real.sqrt (M : ℝ))⁻¹ := by
      calc
        ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹ * (B : ℝ)
            = ((Real.sqrt (M : ℝ))⁻¹ * (B : ℝ)⁻¹) * (B : ℝ) := by
                rw [mul_inv_rev]
        _ = (Real.sqrt (M : ℝ))⁻¹ * ((B : ℝ)⁻¹ * (B : ℝ)) := by ring
        _ = (Real.sqrt (M : ℝ))⁻¹ * 1 := by rw [inv_mul_cancel₀ hBne]
        _ = (Real.sqrt (M : ℝ))⁻¹ := by ring
    simp only [div_eq_mul_inv]
    calc
      (eta_pi * ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) * (B : ℝ) *
          force_pi sig_pi rho Delta R_act
          = eta_pi * (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹ * (B : ℝ)) *
              force_pi sig_pi rho Delta R_act := by ring
      _ = eta_pi * (Real.sqrt (M : ℝ))⁻¹ * force_pi sig_pi rho Delta R_act := by
            rw [hfactor]
  · have h := eq03_v0001_td_residual_decomp M (0 : ℝ) psi P.p4_aux eta_next s_next s_next
    simpa using h

end V0016Cert
