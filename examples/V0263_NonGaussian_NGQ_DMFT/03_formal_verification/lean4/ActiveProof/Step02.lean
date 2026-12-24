import DMFTFoundations

noncomputable section
namespace V0263Cert
open DMFTFoundations

-- Condition on the sampled batch. Critic learned, actor trace, sampling t.
theorem v0263_ngq_step02_dirac_and_kesten_step
    (Fields : Type) (target : Fields) (update : Fields → Param4)
    (test : Fields → Param4 → ℝ)
    (N M B j a : ℕ) (s s_next : ℕ → ℕ) (phi psi : ℕ → Vec)
    (w theta_pi theta_mu : Vec) (sampleReward rho R_act : Vec)
    (gamma sig_pi eta_w eta_pi eta_mu lam b_mu b_pi : ℝ)
    (eta : Vec) (eta_f : ℝ)
    (p_zero : Vec)
    (q_mu : Vec)
    (F : Vec) (c_i c_j u_i u_j v_i v_j : ℝ) :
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
      (1 + dot M eta (psi (s b)) / Real.sqrt (M : ℝ)) * force_w (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j) =
      sumN B (fun b => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (1 + dot M eta (psi (s b)) / Real.sqrt (M : ℝ)) * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) * phi (s b) j)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B (fun b =>
      F b * force_pi sig_pi (rho b)
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) (R_act b) * psi (s b) j) =
      sumN B (fun b => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * F b * rho b *
        (sampleReward b + gamma * proj_V N phi w (s_next b) - proj_V N phi w (s b)) *
        R_act b / sig_pi ^ 2 * psi (s b) j)) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B (fun b =>
      (((1 - gamma) * p_zero (s_next b) / q_mu (s_next b)) + gamma * rho b *
        (1 + dot M eta (psi (s b)) / Real.sqrt (M : ℝ)) -
        (1 + dot M eta (psi (s_next b)) / Real.sqrt (M : ℝ))) * psi (s_next b) j) =
      sumN B (fun b => (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (((1 - gamma) * p_zero (s_next b) / q_mu (s_next b)) + gamma * rho b - 1 +
          (gamma * rho b * dot M eta (psi (s b)) - dot M eta (psi (s_next b))) / Real.sqrt (M : ℝ)) *
        psi (s_next b) j)) ∧
    (((((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) + gamma * rho a * F a) ^ 2 =
      ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) ^ 2 +
      2 * gamma * ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) * rho a * F a + gamma ^ 2 * rho a ^ 2 * F a ^ 2) ∧
     ((c_i + u_i + v_i * F a) * (((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) + gamma * rho a * F a) =
       (c_i + u_i) * ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) +
       ((c_i + u_i) * gamma * rho a + v_i * ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a))) * F a +
       (v_i * gamma * rho a) * F a ^ 2) ∧
     ((c_i + u_i + v_i * F a) * (c_j + u_j + v_j * F a) =
       (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F a +
       (v_i * v_j) * F a ^ 2)) := by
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
  constructor
  · rw [← sumN_scale_l]
    apply sumN_ext
    intro b _
    unfold force_pi
    ring
  constructor
  · rw [← sumN_scale_l]
    apply sumN_ext
    intro b _
    ring
  · have h := eq39_kesten_emphatic_trace_step_and_supercritical_l2
      ((1 - gamma) * p_zero (s_next a) / q_mu (s_next a)) gamma (rho a) (F a) c_i c_j u_i u_j v_i v_j 0
    dsimp only at h
    exact ⟨h.1, h.2.1, h.2.2.1⟩

end V0263Cert
end
