import DMFTFoundations

noncomputable section

namespace V0003Cert

open DMFTFoundations

def step02FwBatch (B : ℕ) (kw rho : ℝ) : ℝ :=
  (kw / Real.sqrt (B : ℝ)) * rho

def step02FwCoupling (cw rho : ℝ) : ℝ :=
  cw * rho

def step02FpiCombined (cpi ka rho R sig2 : ℝ) : ℝ :=
  (cpi * ka * rho / sig2) * R

def step02FpiSplit (cpi ka rho tau sigmu xi sig2 : ℝ) : ℝ :=
  (cpi * ka * rho / sig2) * tau +
    (cpi * ka * rho / sig2) * (sigmu * xi)

def step02Fmu (cmu rho R sig2 : ℝ) : ℝ :=
  (cmu * rho / sig2) * R

theorem v0003_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi sig_mu tau xi i_sp rho f_s f_sp : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (t3 : ℝ → ℝ → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ)
    (c_w c_pi c_mu k_c k_a rhoDeltaPhi rhoDeltaPsi Rres kw : ℝ)
    (hB : (Real.sqrt (B : ℝ)) ≠ 0)
    (hkw : kw = Real.sqrt (B : ℝ) * c_w)
    (hR : Rres = tau + sig_mu * xi)
    (hc_mu : c_mu = 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s) ∧
    (step02FwBatch B kw rhoDeltaPhi +
        step02FpiCombined c_pi k_a rhoDeltaPsi Rres (sig_pi ^ 2)
      = step02FwCoupling c_w rhoDeltaPhi +
        step02FpiSplit c_pi k_a rhoDeltaPsi tau sig_mu xi (sig_pi ^ 2)) ∧
    (step02Fmu c_mu rhoDeltaPsi Rres (sig_pi ^ 2) = 0) := by
  constructor
  · unfold dirac_eval
    rfl
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · ring
  constructor
  · have hFw : step02FwBatch B kw rhoDeltaPhi =
        step02FwCoupling c_w rhoDeltaPhi := by
      unfold step02FwBatch step02FwCoupling
      rw [hkw]
      field_simp [hB] <;> ring
    have hFpi : step02FpiCombined c_pi k_a rhoDeltaPsi Rres (sig_pi ^ 2) =
        step02FpiSplit c_pi k_a rhoDeltaPsi tau sig_mu xi (sig_pi ^ 2) := by
      unfold step02FpiCombined step02FpiSplit
      rw [hR]
      ring
    rw [hFw, hFpi]
  · unfold step02Fmu
    rw [hc_mu]
    ring

end V0003Cert
