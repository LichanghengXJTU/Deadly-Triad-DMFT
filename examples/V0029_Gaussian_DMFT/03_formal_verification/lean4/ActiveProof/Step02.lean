import DMFTFoundations

noncomputable section

namespace V0029Cert

open DMFTFoundations

theorem v0029_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (B : ℕ)
    (c_w c_pi kw kpi fstar fbase fdelta rho Delta_b Rratio Fw Fpi Fw_dec Fpi_dec phis psis i_sp f_sp : ℝ)
    (hkw : kw = Real.sqrt (B : ℝ) * c_w)
    (hkpi : kpi = Real.sqrt (B : ℝ) * c_pi)
    (hfs : fstar = fbase + fdelta)
    (hFw : Fw = fstar * rho * Delta_b * phis)
    (hFpi : Fpi = fstar * rho * Delta_b * Rratio * psis)
    (hFw_dec : Fw_dec = (fbase + fdelta) * rho * Delta_b * phis)
    (hFpi_dec : Fpi_dec = (fbase + fdelta) * rho * Delta_b * Rratio * psis)
    (hsqrt : Real.sqrt (B : ℝ) ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (c_w * Fw + c_pi * Fpi =
      (kw / Real.sqrt (B : ℝ)) * Fw_dec + (kpi / Real.sqrt (B : ℝ)) * Fpi_dec) ∧
    (i_sp + gamma * rho * f_sp - f_sp = (i_sp - f_sp) + gamma * rho * f_sp) := by
  have hcw : (Real.sqrt (B : ℝ) * c_w) / Real.sqrt (B : ℝ) = c_w := by
    field_simp [hsqrt] <;> ring
  have hcpi : (Real.sqrt (B : ℝ) * c_pi) / Real.sqrt (B : ℝ) = c_pi := by
    field_simp [hsqrt] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval t1 (fun y1 => G y1 (t2 y1) (t3 y1 (t2 y1))) := by
              apply congrArg (dirac_eval t1)
              funext y1
              exact eq06_dirac_embedding_elimination (t2 y1) (t3 y1) (fun y2 y3 => G y1 y2 y3)
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · calc
      c_w * Fw + c_pi * Fpi
          = c_w * (fstar * rho * Delta_b * phis) + c_pi * (fstar * rho * Delta_b * Rratio * psis) := by
              rw [hFw, hFpi]
      _ = c_w * ((fbase + fdelta) * rho * Delta_b * phis) + c_pi * ((fbase + fdelta) * rho * Delta_b * Rratio * psis) := by
              rw [hfs]
      _ = (kw / Real.sqrt (B : ℝ)) * Fw_dec + (kpi / Real.sqrt (B : ℝ)) * Fpi_dec := by
              rw [hkw, hkpi, hFw_dec, hFpi_dec, hcw, hcpi]
  · ring

end V0029Cert
