import DMFTFoundations

noncomputable section

namespace V0022Cert

open DMFTFoundations

private def step02_cw (eta_w B N : ℝ) : ℝ :=
  eta_w * ((B * Real.sqrt N)⁻¹)

private def step02_cpi (eta_pi B M : ℝ) : ℝ :=
  eta_pi * ((B * Real.sqrt M)⁻¹)

private def step02_Delta (r gamma wn phisp phi_s N : ℝ) : ℝ :=
  r + gamma * wn * phisp * (Real.sqrt N)⁻¹ - wn * phi_s * (Real.sqrt N)⁻¹

private def step02_R (tau sigma_mu xi : ℝ) : ℝ :=
  tau + sigma_mu * xi

theorem v0022_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (hBpos : (0 : ℝ) < (B : ℝ))
    (gamma eta_w eta_pi sigma_pi sigma_mu : ℝ)
    (w w_R : Vec) (phi : ℕ → Vec) (s s_next : ℕ)
    (k0 rho r phi_s phisp psis tau xi wn i_sp f_s f_sp : ℝ)
    (c_w c_pi kw kc ka Delta R : ℝ)
    (h_cw : c_w = step02_cw eta_w (B : ℝ) (N : ℝ))
    (h_cpi : c_pi = step02_cpi eta_pi (B : ℝ) (M : ℝ))
    (h_kw : kw = Real.sqrt (B : ℝ) * c_w)
    (h_kc : kc = k0)
    (h_ka : ka = 1)
    (h_Delta : Delta = step02_Delta r gamma wn phisp phi_s (N : ℝ))
    (h_R : R = step02_R tau sigma_mu xi) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (c_w * kc * rho * Delta * phi_s +
        c_pi * ka * rho * Delta * R * psis * (sigma_pi ^ 2)⁻¹ =
      (kw * (Real.sqrt (B : ℝ))⁻¹) * k0 * rho *
          (r * phi_s + gamma * wn * phisp * phi_s * (Real.sqrt (N : ℝ))⁻¹ -
            wn * phi_s * phi_s * (Real.sqrt (N : ℝ))⁻¹) +
        (eta_pi * ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) * rho *
          (r + gamma * wn * phisp * (Real.sqrt (N : ℝ))⁻¹ -
            wn * phi_s * (Real.sqrt (N : ℝ))⁻¹) *
          (tau + sigma_mu * xi) * psis * (sigma_pi ^ 2)⁻¹) ∧
    (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s) := by
  have hDirac :
      dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
        = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
    have h := eq06_dirac_embedding_elimination (t1 := t1) (t2 := t2)
      (G := fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
    simpa [dirac_eval] using h
  have hTD :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hsqrtB_ne : Real.sqrt (B : ℝ) ≠ 0 := by
    have hsp : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hBpos
    exact ne_of_gt hsp
  have hkw_scaled : kw * (Real.sqrt (B : ℝ))⁻¹ = c_w := by
    rw [h_kw]
    calc
      (Real.sqrt (B : ℝ) * c_w) * (Real.sqrt (B : ℝ))⁻¹
          = c_w * (Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ))⁻¹) := by ring
      _ = c_w * 1 := by rw [mul_inv_cancel₀ hsqrtB_ne]
      _ = c_w := by ring
  have hForce :
      c_w * kc * rho * Delta * phi_s +
          c_pi * ka * rho * Delta * R * psis * (sigma_pi ^ 2)⁻¹ =
        (kw * (Real.sqrt (B : ℝ))⁻¹) * k0 * rho *
            (r * phi_s + gamma * wn * phisp * phi_s * (Real.sqrt (N : ℝ))⁻¹ -
              wn * phi_s * phi_s * (Real.sqrt (N : ℝ))⁻¹) +
          (eta_pi * ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) * rho *
            (r + gamma * wn * phisp * (Real.sqrt (N : ℝ))⁻¹ -
              wn * phi_s * (Real.sqrt (N : ℝ))⁻¹) *
            (tau + sigma_mu * xi) * psis * (sigma_pi ^ 2)⁻¹ := by
    rw [h_kc, h_ka, hkw_scaled, h_cw, h_cpi, h_Delta, h_R]
    unfold step02_cw step02_cpi step02_Delta step02_R
    ring
  have hRes :
      i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s := by
    ring
  constructor
  · exact hDirac
  constructor
  · exact hTD
  constructor
  · exact hForce
  · exact hRes

end V0022Cert
