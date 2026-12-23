import DMFTFoundations

noncomputable section

namespace V0163Cert

open DMFTFoundations

theorem v0163_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma sig_pi rho Delta a i_src eta_mu b_mu : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R theta_pi theta_mu eta : Vec)
    (s s_next : ℕ)
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
    (dirac_eval t1
        (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ (force_pi sig_pi rho Delta (a - proj_V M psi theta_pi s) =
        (1 / (sig_pi ^ 2)) *
          (rho * Delta * (a - proj_V M psi theta_pi s)))
    ∧ ((1 + proj_V M psi eta s) *
          force_pi sig_pi rho Delta (a - proj_V M psi theta_pi s) =
        (1 + proj_V M psi eta s) *
          ((1 / (sig_pi ^ 2)) *
            (rho * Delta * (a - proj_V M psi theta_pi s))))
    ∧ (i_src + gamma * rho * (1 + proj_V M psi eta s) -
          (1 + proj_V M psi eta s_next) =
        (i_src + gamma * rho - 1) +
          gamma * rho * proj_V M psi eta s - proj_V M psi eta s_next)
    ∧ (((1 - eta_mu) * b_mu + proj_V M psi theta_mu s) -
          proj_V M psi theta_pi s =
        (1 - eta_mu) * b_mu +
          (proj_V M psi theta_mu s - proj_V M psi theta_pi s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    ring
  · unfold force_pi
    ring
  · ring
  · ring

end V0163Cert
