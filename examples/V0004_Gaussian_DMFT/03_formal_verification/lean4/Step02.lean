import DMFTFoundations

noncomputable section

namespace V0004Cert

open DMFTFoundations

theorem v0004_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hB : 0 < B)
    (gamma eta_w eta_pi eta_f sig_pi rho Delta R_act feta idelta feta_next : ℝ)
    (phis phip : ℝ)
    (phi : ℕ → Vec) (w w_R eta psi : Vec) (s s_next : ℕ)
    {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (feta * force_pi sig_pi rho Delta R_act) * phip =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (feta * rho * Delta * R_act / (sig_pi ^ 2)) * phip) ∧
    ((1 + dot M eta psi / Real.sqrt (M : ℝ)) - 1 =
      dot M eta psi / Real.sqrt (M : ℝ)) ∧
    ((((Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
              (rho * Delta * phis) +
          (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
              (feta * force_pi sig_pi rho Delta R_act * phip) +
          (Real.sqrt (B : ℝ) * (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
              ((idelta + gamma * rho * feta - feta_next) * phip)) /
        Real.sqrt (B : ℝ)) =
      ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta * phis) +
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
              (feta * force_pi sig_pi rho Delta R_act * phip) +
          (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
              ((idelta + gamma * rho * feta - feta_next) * phip))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · simp [force_pi, one_div, div_eq_mul_inv]
  · rw [force_pi]
    ring
  · ring
  · have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hsBpos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hBposR
    have hsBne : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt hsBpos
    have hmuldiv (x : ℝ) :
        (Real.sqrt (B : ℝ) * x) / Real.sqrt (B : ℝ) = x := by
      rw [div_eq_mul_inv]
      calc
        (Real.sqrt (B : ℝ) * x) * (Real.sqrt (B : ℝ))⁻¹ =
            (Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ))⁻¹) * x := by ring
        _ = 1 * x := by rw [mul_inv_cancel₀ hsBne]
        _ = x := by rw [one_mul]
    have hnum :
        (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) *
              (rho * Delta * phis) +
          (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
              (feta * force_pi sig_pi rho Delta R_act * phip) +
          (Real.sqrt (B : ℝ) * (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
              ((idelta + gamma * rho * feta - feta_next) * phip) =
        Real.sqrt (B : ℝ) *
          ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta * phis) +
            (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
                (feta * force_pi sig_pi rho Delta R_act * phip) +
            (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
                ((idelta + gamma * rho * feta - feta_next) * phip)) := by
      ring
    rw [hnum]
    exact hmuldiv _

end V0004Cert
