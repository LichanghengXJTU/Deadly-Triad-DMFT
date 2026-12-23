import DMFTFoundations

noncomputable section

namespace V0226Cert

open DMFTFoundations

theorem v0226_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eta_pi k_a sig_pi rho Delta tau sig_mu xi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ)
    (x : ℕ) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (H : ℕ → ℕ → ℕ → ℝ) :
    (dirac_eval x
        (fun y => dirac_eval (f y)
          (fun z => dirac_eval (g y z) (fun u => H y z u)))
      = H x (f x) (g x (f x))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (((k_a * force_pi sig_pi rho Delta (tau + sig_mu * xi)) *
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))))
      = (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (k_a * (rho * Delta * (tau + sig_mu * xi) / sig_pi ^ 2))) ∧
    (force_pi sig_pi rho Delta (tau + sig_mu * xi) * proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          ((rho * Delta * (tau + sig_mu * xi) / sig_pi ^ 2) * dot N w (phi s))) := by
  constructor
  · calc
      dirac_eval x
          (fun y => dirac_eval (f y)
            (fun z => dirac_eval (g y z) (fun u => H y z u)))
        = dirac_eval (g x (f x)) (fun u => H x (f x) u) :=
          eq06_dirac_embedding_elimination x f
            (fun y z => dirac_eval (g y z) (fun u => H y z u))
      _ = H x (f x) (g x (f x)) := rfl
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · unfold force_pi
    ring
  · unfold force_pi proj_V
    ring

end V0226Cert
