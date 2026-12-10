import DMFTFoundations

noncomputable section
namespace V0002Cert
open DMFTFoundations

theorem v0002_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma rho f_s f_sp i_sp k0 Delta phi_s psi sig_pi sig_mu tau xi : ℝ)
    (c_w c_pi c_mu rho_mu Delta_mu phi_mu eta_mu : ℝ)
    (hc_mu_def : c_mu = eta_mu / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (h_eta_mu : eta_mu = 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (Y1 Y2 Y3 : Type*)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1 (fun y1 =>
       dirac_eval (t2 y1) (fun y2 =>
         dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
     = G t1 (t2 t1) (t3 (t2 t1)))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       (Real.sqrt (N : ℝ))⁻¹ *
         (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s)
    ∧ (c_w * ((B : ℝ) * (rho * Delta * phi_s))
        = (Real.sqrt (B : ℝ) * c_w) *
          (Real.sqrt (B : ℝ) * (rho * Delta * phi_s)))
    ∧ (c_pi * ((B : ℝ) * (k0 * rho * Delta * (tau + sig_mu * xi) * psi / sig_pi ^ 2))
        = (Real.sqrt (B : ℝ) * c_pi) *
          (Real.sqrt (B : ℝ) * (k0 * rho * Delta * (tau + sig_mu * xi) * psi / sig_pi ^ 2)))
    ∧ (c_mu * ((B : ℝ) * (rho_mu * Delta_mu * phi_mu)) = 0) := by
  have hBmul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) := by
    rw [← pow_two]
    exact Real.sq_sqrt (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [dirac_eval] using
      (eq06_dirac_embedding_elimination t1
        (fun y1 => t3 (t2 y1))
        (fun y1 y3 => G y1 (t2 y1) y3))
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · ring
  · calc
      c_w * ((B : ℝ) * (rho * Delta * phi_s))
          = (c_w * (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ))) *
              (rho * Delta * phi_s) := by
            rw [hBmul]
            ring
      _ = (Real.sqrt (B : ℝ) * c_w) *
            (Real.sqrt (B : ℝ) * (rho * Delta * phi_s)) := by
            ring
  · calc
      c_pi * ((B : ℝ) * (k0 * rho * Delta * (tau + sig_mu * xi) * psi / sig_pi ^ 2))
          = (c_pi * (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ))) *
              (k0 * rho * Delta * (tau + sig_mu * xi) * psi / sig_pi ^ 2) := by
            rw [hBmul]
            ring
      _ = (Real.sqrt (B : ℝ) * c_pi) *
            (Real.sqrt (B : ℝ) *
              (k0 * rho * Delta * (tau + sig_mu * xi) * psi / sig_pi ^ 2)) := by
            ring
  · have hc0 : c_mu = 0 := by
      rw [hc_mu_def, h_eta_mu]
      simp
    rw [hc0]
    ring

end V0002Cert
