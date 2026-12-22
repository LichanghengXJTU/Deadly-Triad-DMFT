import DMFTFoundations

noncomputable section

namespace V0105Cert

open DMFTFoundations

theorem v0105_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ) (gamma b_mu sig_pi rho Delta a i_next k_c etapi c_eta : ℝ)
    (phi psi : ℕ → Vec) (w w_R theta_pi theta_mu eta : Vec) (s s_next : ℕ)
    (sM : ℝ) (hB : (B : ℝ) ≠ 0) (hsM : sM ≠ 0) (hsig : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
        = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta (a - proj_V M psi theta_pi s)
        = (rho * Delta * a - rho * Delta * proj_V M psi theta_pi s) / (sig_pi ^ 2)) ∧
    (c_eta * (i_next + gamma * rho * k_c - (1 + proj_V M psi eta s_next))
        = c_eta * ((i_next - 1) + gamma * rho * k_c - proj_V M psi eta s_next)) ∧
    (b_mu + proj_V M psi theta_mu s - proj_V M psi theta_pi s
        = b_mu + (proj_V M psi theta_mu s - proj_V M psi theta_pi s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    ring
  · ring
  · ring

end V0105Cert
