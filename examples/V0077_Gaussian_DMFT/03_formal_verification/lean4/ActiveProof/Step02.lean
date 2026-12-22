import DMFTFoundations

noncomputable section

namespace V0077Cert

open DMFTFoundations

theorem v0077_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi eta_mu rho Delta R_act : ℝ)
    (sB sN sM cw cpi : ℝ)
    (phi : ℕ → Vec) (P : Param3) (w_R : Vec) (s s_next : ℕ)
    (F_w F_pi : ℕ → ℝ)
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (hsB : sB ≠ 0) (hsN : sN ≠ 0) (hsM : sM ≠ 0)
    (hBsq : sB * sB = (B : ℝ))
    (hNsq : sN * sN = (N : ℝ))
    (hMsq : sM * sM = (M : ℝ))
    (hcw : cw = eta_w / ((B : ℝ) * sN))
    (hcpi : cpi = eta_pi / ((B : ℝ) * sM))
    (hmu : eta_mu = 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p_w j) (phi s) + gamma * dot N P.p_w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act / (sig_pi ^ 2)) ∧
    (sB * cw = eta_w / (sB * sN)) ∧
    (sB * cpi = eta_pi / (sB * sM)) ∧
    (sumN B (fun b => cw * F_w b) = cw * sumN B F_w) ∧
    (sumN B (fun b => cpi * F_pi b) = cpi * sumN B F_pi) ∧
    (eta_mu / ((B : ℝ) * sM) = 0) := by
  have hsBsN : sB * sN ≠ 0 := mul_ne_zero hsB hsN
  have hsBsBsN : sB * sB * sN ≠ 0 := mul_ne_zero (mul_ne_zero hsB hsB) hsN
  have hsBsM : sB * sM ≠ 0 := mul_ne_zero hsB hsM
  have hsBsBsM : sB * sB * sM ≠ 0 := mul_ne_zero (mul_ne_zero hsB hsB) hsM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact @eq06_dirac_embedding_elimination Y1 Y2 t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · rfl
  · calc
      sB * cw = sB * (eta_w / ((B : ℝ) * sN)) := by rw [hcw]
      _ = eta_w / (sB * sN) := by
        rw [← hBsq]
        field_simp [hsBsN, hsBsBsN]
        ring
  · calc
      sB * cpi = sB * (eta_pi / ((B : ℝ) * sM)) := by rw [hcpi]
      _ = eta_pi / (sB * sM) := by
        rw [← hBsq]
        field_simp [hsBsM, hsBsBsM]
        ring
  · exact sumN_scale_l B cw F_w
  · exact sumN_scale_l B cpi F_pi
  · rw [hmu]
    exact zero_div _

end V0077Cert
