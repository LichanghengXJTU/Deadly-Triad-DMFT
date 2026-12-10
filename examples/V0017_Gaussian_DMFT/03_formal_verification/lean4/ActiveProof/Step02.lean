import DMFTFoundations

noncomputable section

namespace V0017Cert

open DMFTFoundations

theorem v0017_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*} (t1 : Y1) (t2 : Y1 → Y2)
    (t3 : Y1 → Y2 → Y3) (G : Y1 → Y2 → Y3 → ℝ)
    (N M : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ) (i_sp f_sp f_s rho gamma_e : ℝ)
    (B : ℕ) (eta_w eta_pi eta_mu : ℝ)
    (Fw1 Fw2 Fpi1 Fpi2 Fmu1 Fmu2 : ℝ) (h_mu : eta_mu = 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
        proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (i_sp + gamma_e * rho * f_s - f_sp =
      (i_sp - f_sp) + gamma_e * rho * f_s) ∧
    ((eta_w * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹) * (Fw1 + Fw2) +
        (eta_pi * ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) * (Fpi1 + Fpi2) =
      (eta_w * (Fw1 + Fw2)) * ((B : ℝ) * Real.sqrt (N : ℝ))⁻¹ +
        (eta_pi * (Fpi1 + Fpi2)) * ((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) ∧
    (eta_mu * (Fmu1 + Fmu2) = 0) := by
  constructor
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
          exact eq06_dirac_embedding_elimination t1 t2
            (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
          unfold dirac_eval
          rfl
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · ring
  constructor
  · ring
  · rw [h_mu]
    ring

end V0017Cert
