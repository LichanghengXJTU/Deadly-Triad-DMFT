import DMFTFoundations

noncomputable section

namespace V0114Cert

open DMFTFoundations

theorem v0114_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma rho_force Delta_f sig_pi : ℝ) (h_pi : sig_pi ≠ 0)
    (eta_w eta_pi eta_mu : ℝ) (h_eta_mu : eta_mu = 0)
    (c_w c_pi c_mu k_w k_pi b_mu : ℝ)
    (h_cw : c_w = eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
    (h_cpi : c_pi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (h_cmu : c_mu = eta_mu / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (h_kw : k_w = Real.sqrt (B : ℝ) * c_w)
    (h_kpi : k_pi = Real.sqrt (B : ℝ) * c_pi)
    (h_bmu : b_mu = (3 : ℝ) / 10)
    (p : Param3) (phi psi : ℕ → Vec) (w_R : Vec) (s s_next : ℕ)
    (a R_act x_s : ℝ)
    (hR : R_act = a - (Real.sqrt (M : ℝ))⁻¹ * dot M p.p_pi (psi s))
    (Fw Fpi Fmu : ℕ → ℝ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (t3 : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
      dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi p.p_w s_next -
        proj_V N phi p.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - p.p_w j) (phi s) +
            gamma * dot N p.p_w (phi s_next)))
    ∧ (c_mu = 0)
    ∧ (c_mu * sumN B Fmu = 0)
    ∧ (c_w * ((B : ℝ) * Real.sqrt (N : ℝ)) = eta_w)
    ∧ (c_pi * ((B : ℝ) * Real.sqrt (M : ℝ)) = eta_pi)
    ∧ (k_w * Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) = eta_w)
    ∧ (k_pi * Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ) = eta_pi)
    ∧ (((B : ℝ) * Real.sqrt (N : ℝ)) * (c_w * sumN B Fw) = eta_w * sumN B Fw)
    ∧ (Real.sqrt (B : ℝ) * (c_w * sumN B Fw) = k_w * sumN B Fw)
    ∧ (((B : ℝ) * Real.sqrt (M : ℝ)) * (c_pi * sumN B Fpi) = eta_pi * sumN B Fpi)
    ∧ ((Real.sqrt (N : ℝ))⁻¹ *
        dot N p.p_w (fun j =>
          ((1 + x_s / 2) * rho_force * Delta_f) * phi s j) =
        ((1 + x_s / 2) * rho_force * Delta_f) *
          proj_V N phi p.p_w s)
    ∧ (sig_pi ^ 2 * force_pi sig_pi rho_force Delta_f R_act =
        rho_force * Delta_f *
          (a - (Real.sqrt (M : ℝ))⁻¹ * dot M p.p_pi (psi s)))
    ∧ (b_mu = (3 : ℝ) / 10) := by
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hsBpos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hBposR
  have hsNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNposR
  have hsMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMposR
  have hsBne : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt hsBpos
  have hsNne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsNpos
  have hsMne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hsMpos
  have hBsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hBposR)
  have hBNne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hBne hsNne
  have hBMne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsMne

  have hdot_scale_r : ∀ (c : ℝ) (u v : Vec),
      dot N u (fun j => c * v j) = c * dot N u v := by
    intro c u v
    unfold dot
    calc
      sumN N (fun j => u j * (c * v j)) =
          sumN N (fun j => (u j * v j) * c) :=
        sumN_ext N (fun j => u j * (c * v j))
          (fun j => (u j * v j) * c) (by intro j hj; ring)
      _ = sumN N (fun j => u j * v j) * c :=
        sumN_scale_r N c (fun j => u j * v j)
      _ = c * sumN N (fun j => u j * v j) := by ring

  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        G t1 (t2 t1) (t3 t1 (t2 t1)) := by
    calc
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
          dirac_eval (t2 t1) (fun y2 =>
            dirac_eval (t3 t1 y2) (fun y3 => G t1 y2 y3)) := by rfl
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) :=
          eq06_dirac_embedding_elimination (t2 t1)
            (fun y2 => t3 t1 y2) (fun y2 y3 => G t1 y2 y3)

  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi p.p_w s_next -
          proj_V N phi p.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - p.p_w j) (phi s) +
            gamma * dot N p.p_w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi p.p_w w_R s s_next

  have hc_mu_zero : c_mu = 0 := by
    rw [h_cmu, h_eta_mu]
    simp

  have hFmu_zero : c_mu * sumN B Fmu = 0 := by
    rw [hc_mu_zero]
    ring

  have hc_w_mul : c_w * ((B : ℝ) * Real.sqrt (N : ℝ)) = eta_w := by
    rw [h_cw]
    exact div_mul_cancel₀ eta_w hBNne

  have hc_pi_mul : c_pi * ((B : ℝ) * Real.sqrt (M : ℝ)) = eta_pi := by
    rw [h_cpi]
    exact div_mul_cancel₀ eta_pi hBMne

  have hkw_eq : k_w * Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) = eta_w := by
    calc
      k_w * Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) =
          (Real.sqrt (B : ℝ) * c_w) * Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) := by rw [h_kw]
      _ = c_w * ((Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * Real.sqrt (N : ℝ)) := by ring
      _ = c_w * ((B : ℝ) * Real.sqrt (N : ℝ)) := by rw [hBsq]
      _ = eta_w := hc_w_mul

  have hkpi_eq : k_pi * Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ) = eta_pi := by
    calc
      k_pi * Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ) =
          (Real.sqrt (B : ℝ) * c_pi) * Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ) := by rw [h_kpi]
      _ = c_pi * ((Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * Real.sqrt (M : ℝ)) := by ring
      _ = c_pi * ((B : ℝ) * Real.sqrt (M : ℝ)) := by rw [hBsq]
      _ = eta_pi := hc_pi_mul

  have hB_dw : ((B : ℝ) * Real.sqrt (N : ℝ)) * (c_w * sumN B Fw) =
      eta_w * sumN B Fw := by
    rw [← hc_w_mul]
    ring

  have hkw_force : Real.sqrt (B : ℝ) * (c_w * sumN B Fw) =
      k_w * sumN B Fw := by
    rw [h_kw]
    ring

  have hB_dpi : ((B : ℝ) * Real.sqrt (M : ℝ)) * (c_pi * sumN B Fpi) =
      eta_pi * sumN B Fpi := by
    rw [← hc_pi_mul]
    ring

  have hlearn_proj :
      (Real.sqrt (N : ℝ))⁻¹ *
          dot N p.p_w (fun j =>
            ((1 + x_s / 2) * rho_force * Delta_f) * phi s j) =
        ((1 + x_s / 2) * rho_force * Delta_f) *
          proj_V N phi p.p_w s := by
    unfold proj_V
    rw [hdot_scale_r ((1 + x_s / 2) * rho_force * Delta_f)
      p.p_w (phi s)]
    ring

  have hactor :
      sig_pi ^ 2 * force_pi sig_pi rho_force Delta_f R_act =
        rho_force * Delta_f *
          (a - (Real.sqrt (M : ℝ))⁻¹ * dot M p.p_pi (psi s)) := by
    rw [hR]
    unfold force_pi
    have hsig2ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 h_pi
    rw [mul_comm]
    exact div_mul_cancel₀ (rho_force * Delta_f *
      (a - (Real.sqrt (M : ℝ))⁻¹ * dot M p.p_pi (psi s))) hsig2ne

  exact ⟨hdirac, htd, hc_mu_zero, hFmu_zero,
    hc_w_mul, hc_pi_mul,
    hkw_eq, hkpi_eq,
    hB_dw, hkw_force, hB_dpi,
    hlearn_proj, hactor, h_bmu⟩

end V0114Cert
