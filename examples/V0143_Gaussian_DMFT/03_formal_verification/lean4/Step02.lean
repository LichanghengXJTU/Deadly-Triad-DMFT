import DMFTFoundations

noncomputable section

namespace V0143Cert

open DMFTFoundations

theorem v0143_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (eta_w eta_pi eta_mu gamma sig_pi sig_mu : ℝ)
    (P : Param3) (phi : ℕ → Vec) (w_R : Vec) (s s_next : ℕ)
    {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (k rho Delta R_act : ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hN : Real.sqrt (N : ℝ) ≠ 0)
    (hM : Real.sqrt (M : ℝ) ≠ 0)
    (hsig : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - P.p_w j) (phi s) +
        gamma * dot N P.p_w (phi s_next))) ∧
    (sig_pi ^ 2 * force_pi sig_pi rho Delta R_act = rho * Delta * R_act) ∧
    (((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * k * rho * Delta *
        (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next -
          proj_V N phi P.p_w s)) *
        ((B : ℝ) * Real.sqrt (N : ℝ)) =
      eta_w * k * rho * Delta *
        ((Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - P.p_w j) (phi s) +
          gamma * dot N P.p_w (phi s_next)))) ∧
    (((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * k * rho * Delta * R_act /
        (sig_pi ^ 2)) *
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) =
      eta_pi * k * rho * Delta * R_act) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · unfold force_pi
    have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    calc
      sig_pi ^ 2 * (rho * Delta * R_act / (sig_pi ^ 2))
          = sig_pi ^ 2 * (rho * Delta * R_act * (sig_pi ^ 2)⁻¹) := by rw [div_eq_mul_inv]
      _ = rho * Delta * R_act * (sig_pi ^ 2 * (sig_pi ^ 2)⁻¹) := by ring
      _ = rho * Delta * R_act * 1 := by rw [mul_inv_cancel₀ hsig2]
      _ = rho * Delta * R_act := by ring
  · have hdenN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB hN
    rw [eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next]
    calc
      ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * k * rho * Delta *
          ((Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - P.p_w j) (phi s) +
            gamma * dot N P.p_w (phi s_next)))) *
          ((B : ℝ) * Real.sqrt (N : ℝ))
          = ((eta_w * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹) * k * rho * Delta *
              ((Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - P.p_w j) (phi s) +
                gamma * dot N P.p_w (phi s_next)))) *
              ((B : ℝ) * Real.sqrt (N : ℝ)) := by rw [div_eq_mul_inv]
      _ = eta_w * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹ * k * rho * Delta *
              ((Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - P.p_w j) (phi s) +
                gamma * dot N P.p_w (phi s_next))) *
              ((B : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = eta_w * k * rho * Delta *
              ((Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - P.p_w j) (phi s) +
                gamma * dot N P.p_w (phi s_next))) *
              (((B : ℝ) * Real.sqrt (N : ℝ))⁻¹ * ((B : ℝ) * Real.sqrt (N : ℝ))) := by ring
      _ = eta_w * k * rho * Delta *
              ((Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - P.p_w j) (phi s) +
                gamma * dot N P.p_w (phi s_next))) * 1 := by rw [inv_mul_cancel₀ hdenN]
      _ = eta_w * k * rho * Delta *
              ((Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - P.p_w j) (phi s) +
                gamma * dot N P.p_w (phi s_next))) := by ring
  · have hdenM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hM
    have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    calc
      ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * k * rho * Delta * R_act /
          (sig_pi ^ 2)) *
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)
          = ((eta_pi * ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) * k * rho * Delta * R_act *
              (sig_pi ^ 2)⁻¹) *
              ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) := by rw [div_eq_mul_inv, div_eq_mul_inv]
      _ = eta_pi * k * rho * Delta * R_act *
              (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹ * ((B : ℝ) * Real.sqrt (M : ℝ))) *
              ((sig_pi ^ 2)⁻¹ * (sig_pi ^ 2)) := by ring
      _ = eta_pi * k * rho * Delta * R_act * 1 * 1 := by rw [inv_mul_cancel₀ hdenM, inv_mul_cancel₀ hsig2]
      _ = eta_pi * k * rho * Delta * R_act := by ring

end V0143Cert
