import DMFTFoundations

noncomputable section
namespace V0252Cert
open DMFTFoundations

-- Condition on the sampled batch. Critic exact, actor exact, sampling t.
theorem v0252_step02_dirac_embedding_and_td_decomp
    (Fields : Type) (target : Fields) (update : Fields → Param3)
    (test : Fields → Param3 → ℝ)
    (N M B j a : ℕ) (s s_next : ℕ → ℕ) (phi psi : ℕ → Vec)
    (w theta_pi theta_mu : Vec) (sampleReward rho R_act : Vec)
    (gamma sig_pi eta_w eta_pi eta_mu lam b_mu b_pi : ℝ)
    (d_pi : Vec)
    (q_mu : Vec) :
    (dirac_eval target (fun y => dirac_eval (update y) (fun z => test y z)) =
      test target (update target)) ∧
    ((sampleReward a + gamma * proj_V N phi w (s_next a) - proj_V N phi w (s a)) =
      sampleReward a + (gamma * dot N w (phi (s_next a)) - dot N w (phi (s a))) / Real.sqrt (N : ℝ)) ∧
    ((b_mu + dot M theta_mu (psi (s a)) / Real.sqrt (M : ℝ)) -
      (b_pi + dot M theta_pi (psi (s a)) / Real.sqrt (M : ℝ)) =
      b_mu - b_pi + (dot M theta_mu (psi (s a)) - dot M theta_pi (psi (s a))) / Real.sqrt (M : ℝ)) ∧
    (theta_mu j + eta_mu * (theta_pi j - theta_mu j) =
      eta_mu * theta_pi j + (1 - eta_mu) * theta_mu j) ∧
    (theta_pi j - eta_pi * lam * (theta_pi j - theta_mu j) =
      (1 - eta_pi * lam) * theta_pi j + eta_pi * lam * theta_mu j) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * sumN B (fun b =>
      (d_pi (s b) / q_mu (s b)) * force_w (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j) =
      sumN B (fun b => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (d_pi (s b) / q_mu (s b)) * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B (fun b =>
      (d_pi (s b) / q_mu (s b)) * force_pi sig_pi (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) (R_act b) * psi (s b) j) =
      sumN B (fun b => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (d_pi (s b) / q_mu (s b)) * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) *
        R_act b / sig_pi ^ 2 * psi (s b) j)) := by
  constructor
  · exact eq06_dirac_embedding_elimination target update test
  constructor
  · unfold proj_V
    ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · rw [← sumN_scale_l]
    apply sumN_ext
    intro b _
    unfold force_w
    ring
  · rw [← sumN_scale_l]
    apply sumN_ext
    intro b _
    unfold force_pi
    ring

end V0252Cert
end
