import DMFTFoundations
noncomputable section
namespace V0027Cert
open DMFTFoundations

theorem v0027_step02_dirac_embedding_and_td_decomp
    (N B : ℕ) (gamma rho Deltaw phis : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (t3 : ℝ → ℝ → ℝ) (G : ℝ → ℝ → ℝ → ℝ)
    (i_sp f_sp f_s : ℝ) (dpi qmu sigmu xi tau psis sigpi : ℝ) :
    (dirac_eval t1 (fun y1 : ℝ =>
        dirac_eval (t2 y1) (fun y2 : ℝ =>
          dirac_eval (t3 y1 y2) (fun y3 : ℝ => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    ((B : ℝ) * (dpi / qmu) * rho * Deltaw * phis +
        (B : ℝ) * rho * Deltaw * (sigmu * xi - tau) * psis / sigpi ^ 2 =
      (B : ℝ) * rho * Deltaw * ((dpi / qmu) * phis +
        (sigmu * xi - tau) * psis / sigpi ^ 2)) ∧
    (i_sp + gamma * rho * f_s - f_sp = (i_sp - f_sp) + gamma * rho * f_s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [dirac_eval] using
      (eq06_dirac_embedding_elimination t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · ring
  · ring
end V0027Cert
