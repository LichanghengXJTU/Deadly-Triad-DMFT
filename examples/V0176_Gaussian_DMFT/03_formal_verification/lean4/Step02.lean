import DMFTFoundations

noncomputable section

namespace V0176Cert

open DMFTFoundations

theorem v0176_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (hN : (0 : ℝ) < (N : ℝ))
    (hM : (0 : ℝ) < (M : ℝ))
    (hB : (0 : ℝ) < (B : ℝ))
    (P : Param3)
    (gamma eta_w eta_pi eta_mu sig_pi rho Delta a : ℝ)
    (phi psi : ℕ → Vec)
    (w_R : Vec)
    (s s_next : ℕ) :
    (dirac_eval s (fun y1 => dirac_eval s_next (fun y2 => (y1 : ℝ) + (y2 : ℝ)))
      = (s : ℝ) + (s_next : ℝ))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next
        - proj_V N phi P.p_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s)
            + gamma * dot N P.p_w (phi s_next)))
    ∧
    (force_pi sig_pi rho Delta (a - proj_V M psi P.p_pi s)
      = rho * Delta * (a - proj_V M psi P.p_pi s) / sig_pi ^ 2)
    ∧
    (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
      = eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)))
    ∧
    (Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
      = eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)))
    ∧
    (proj_V M psi (fun j => P.p_mu j + eta_mu * (P.p_pi j - P.p_mu j)) s
      = proj_V M psi P.p_mu s
          + eta_mu * (proj_V M psi P.p_pi s - proj_V M psi P.p_mu s)) := by
  have scale_step :
      ∀ (x y eta b : ℝ), x ≠ 0 → y ≠ 0 → b = x * x →
        x * (eta / (b * y)) = eta / (x * y) := by
    intro x y eta b hx hy hb
    have hxx : x * x ≠ 0 := mul_ne_zero hx hx
    have hprod : x * x * y ≠ 0 := mul_ne_zero hxx hy
    rw [hb]
    field_simp [hx, hy, hxx, hprod]
    ring
  have hBnonneg : (0 : ℝ) ≤ (B : ℝ) := le_of_lt hB
  have hBsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt hBnonneg
  have hsBpos : (0 : ℝ) < Real.sqrt (B : ℝ) :=
    Real.sqrt_pos.mpr hB
  have hsBnz : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt hsBpos
  have hsNpos : (0 : ℝ) < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos.mpr hN
  have hsNnz : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsNpos
  have hsMpos : (0 : ℝ) < Real.sqrt (M : ℝ) :=
    Real.sqrt_pos.mpr hM
  have hsMnz : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsMpos
  constructor
  · exact eq06_dirac_embedding_elimination s (fun _ => s_next)
      (fun y1 y2 => (y1 : ℝ) + (y2 : ℝ))
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
    · constructor
      · unfold force_pi
        rfl
      · constructor
        · exact scale_step (Real.sqrt (B : ℝ)) (Real.sqrt (N : ℝ))
            eta_w (B : ℝ) hsBnz hsNnz hBsq.symm
        · constructor
          · exact scale_step (Real.sqrt (B : ℝ)) (Real.sqrt (M : ℝ))
              eta_pi (B : ℝ) hsBnz hsMnz hBsq.symm
          · unfold proj_V
            rw [dot_add_l, dot_scale_l, dot_sub_l]
            ring

end V0176Cert
