import DMFTFoundations

noncomputable section

namespace V0038Cert

open DMFTFoundations

theorem v0038_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 Y4 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (t4 : Y1 → Y2 → Y3 → Y4)
    (G : Y1 → Y2 → Y3 → Y4 → ℝ)
    (N M B : ℕ)
    (gamma etav rho Deltab phis psiState i_next f_next psiNext cw ceta
      cpi k0 a m_pi sig_pi psi_pi i_sp f_s f_sp : ℝ)
    (w w_R : Vec) (phi : ℕ → Vec) (s s_next : ℕ) :
    dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 =>
          dirac_eval (t4 y1 y2 y3) (fun y4 => G y1 y2 y3 y4)))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)) (t4 t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))
    ∧
    Real.sqrt (B : ℝ) * cw * rho * Deltab * phis *
        (1 + etav * psiState / Real.sqrt (M : ℝ)) =
      (Real.sqrt (B : ℝ) * cw) * rho * Deltab * phis +
        Real.sqrt (B : ℝ) * cw * rho * Deltab * phis * etav * psiState /
          Real.sqrt (M : ℝ)
    ∧
    Real.sqrt (B : ℝ) * ceta *
        (i_next + gamma * rho * (1 + etav * psiState / Real.sqrt (M : ℝ)) - f_next) *
        psiNext =
      Real.sqrt (B : ℝ) * ceta * (i_next - f_next) * psiNext +
        Real.sqrt (B : ℝ) * ceta * gamma * rho *
          (1 + etav * psiState / Real.sqrt (M : ℝ)) * psiNext
    ∧
    cpi * k0 * rho * Deltab * ((a - m_pi) / sig_pi ^ 2) * psi_pi =
      cpi * k0 * rho * Deltab * (a / sig_pi ^ 2) * psi_pi -
        cpi * k0 * rho * Deltab * (m_pi / sig_pi ^ 2) * psi_pi
    ∧
    i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s := by
  constructor
  · rfl
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  · ring

end V0038Cert
