import DMFTFoundations

noncomputable section

namespace V0002Cert

open DMFTFoundations

theorem v0002_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma eta_w eta_pi sig_pi rho Delta R_act k0 psi Fw : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (Y1 Y2 Y3 : Type*) (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next))) ∧
    ((B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * Fw
      = (eta_w / Real.sqrt (N : ℝ)) * Fw) ∧
    ((B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (k0 * force_pi sig_pi rho Delta R_act * psi)
      = (eta_pi / Real.sqrt (M : ℝ)) *
          (k0 * force_pi sig_pi rho Delta R_act * psi)) ∧
    (force_pi sig_pi rho Delta R_act
      = rho * Delta * R_act * (1 / sig_pi ^ 2)) := by
  have hdirac :
      dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
        = G t1 (t2 t1) (t3 (t2 t1)) := by
    rw [eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))]
    rfl
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun j => w_R j - w j) (phi s) +
              gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hBreal_pos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast hB
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBreal_pos
  have hNreal_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast hN
  have hNsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNreal_pos
  have hNsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hNsqrt_pos
  have hMreal_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hM
  have hMsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMreal_pos
  have hMsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hMsqrt_pos
  have hcw_scale :
      (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
        = eta_w / Real.sqrt (N : ℝ) := by
    have hBsqrtN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hBne hNsqrt_ne
    field_simp [hBsqrtN_ne, hNsqrt_ne, hBne] <;> ring
  have hcpi_scale :
      (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
        = eta_pi / Real.sqrt (M : ℝ) := by
    have hBsqrtM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero hBne hMsqrt_ne
    field_simp [hBsqrtM_ne, hMsqrt_ne, hBne] <;> ring
  have hFw_scale :
      (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * Fw
        = (eta_w / Real.sqrt (N : ℝ)) * Fw := by
    rw [hcw_scale]
  have hFpi_scale :
      (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            (k0 * force_pi sig_pi rho Delta R_act * psi)
        = (eta_pi / Real.sqrt (M : ℝ)) *
            (k0 * force_pi sig_pi rho Delta R_act * psi) := by
    rw [hcpi_scale]
  have hforce :
      force_pi sig_pi rho Delta R_act
        = rho * Delta * R_act * (1 / sig_pi ^ 2) := by
    unfold force_pi
    rw [one_div]
    exact div_eq_mul_inv (rho * Delta * R_act) (sig_pi ^ 2)
  exact And.intro hdirac
    (And.intro htd
      (And.intro hFw_scale
        (And.intro hFpi_scale hforce)))

end V0002Cert
