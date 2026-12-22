import DMFTFoundations

noncomputable section

namespace V0088Cert

open DMFTFoundations

theorem v0088_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (hN : 0 < N) (hB : 0 < B)
    (P : Param3) (phi : ℕ → Vec) (w_R : Vec) (s s_next : ℕ)
    (gamma eta_w eta_pi : ℝ)
    (sig_pi rho Delta R_act a m_pi : ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next -
        proj_V N phi P.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p_w j) (phi s) +
          gamma * dot N P.p_w (phi s_next))) ∧
    (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
      eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (force_pi sig_pi rho Delta R_act =
      (1 / (sig_pi ^ 2)) * (rho * Delta * R_act)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        force_pi sig_pi rho Delta R_act =
      eta_pi * ((1 / (sig_pi ^ 2)) * (rho * Delta * R_act)) /
        ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (force_pi sig_pi rho Delta (a - m_pi) =
      (rho * Delta * a) / (sig_pi ^ 2) -
        (rho * Delta * m_pi) / (sig_pi ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1))
              (fun y3 => G t1 (t2 t1) y3) := by
            exact eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 => dirac_eval (t3 y1 y2)
                (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
            rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hB0 : (0 : ℝ) ≤ (B : ℝ) := le_of_lt hBpos
    let sB : ℝ := Real.sqrt (B : ℝ)
    let sN : ℝ := Real.sqrt (N : ℝ)
    change sB * (eta_w / ((B : ℝ) * sN)) = eta_w / (sB * sN)
    have hBsq : sB * sB = (B : ℝ) := by
      dsimp only [sB]
      exact Real.mul_self_sqrt hB0
    have hsBpos : 0 < sB := by
      dsimp only [sB]
      exact Real.sqrt_pos.mpr hBpos
    have hsNpos : 0 < sN := by
      dsimp only [sN]
      exact Real.sqrt_pos.mpr hNpos
    have hsBne : sB ≠ 0 := ne_of_gt hsBpos
    have hsNne : sN ≠ 0 := ne_of_gt hsNpos
    have hden : (sB * sB) * sN ≠ 0 :=
      mul_ne_zero (mul_ne_zero hsBne hsBne) hsNne
    have hden2 : sB * sN ≠ 0 := mul_ne_zero hsBne hsNne
    rw [← hBsq]
    field_simp [hden, hden2] <;> ring
  · unfold force_pi
    simp only [div_eq_mul_inv, one_mul]
    ring
  · unfold force_pi
    simp only [div_eq_mul_inv, one_mul]
    ring
  · unfold force_pi
    simp only [div_eq_mul_inv]
    ring

end V0088Cert
