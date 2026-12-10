import DMFTFoundations

noncomputable section

namespace V0031Cert

open DMFTFoundations

theorem v0031_step03_multi_iteration_fourier_split
    (L N M B D : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3) (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ)
    (c : ℝ) (u : Vec) (coef : ℕ → ℕ → ℝ) (feat : ℕ → ℕ → Vec) :
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        (s_of n) (s_next_of n) +
      dot D u (fun j => c * sumN B (fun b => coef n b * feat n b j))) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n)) +
    sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)) +
    sumN L (fun n =>
      sumN B (fun b => dot D (fun j => c * coef n b * u j) (feat n b))) := by
  have hbase := eq07b_multi_iteration_fourier_split L N M B gamma b_mu cw cpi cmu phi psi w_R X_path Xhat_path J_path aux_path s_of s_next_of
  have hextra : ∀ n : ℕ,
      dot D u (fun j => c * sumN B (fun b => coef n b * feat n b j)) =
      sumN B (fun b => dot D (fun j => c * coef n b * u j) (feat n b)) := by
    intro n
    exact dot_sumN_swap D B c u (coef n) (feat n)
  calc
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        (s_of n) (s_next_of n) +
      dot D u (fun j => c * sumN B (fun b => coef n b * feat n b j)))
        = sumN L (fun n =>
          S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
            (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
            (s_of n) (s_next_of n) +
          sumN B (fun b => dot D (fun j => c * coef n b * u j) (feat n b))) := by
          apply sumN_ext
          intro i hi
          rw [hextra i]
    _ = sumN L (fun n =>
          S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
            (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
            (s_of n) (s_next_of n)) +
        sumN L (fun n =>
          sumN B (fun b => dot D (fun j => c * coef n b * u j) (feat n b))) := by
          rw [sumN_plus]
    _ = (sumN L (fun n =>
          S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
            (Xhat_path n) (J_path n) (aux_path n)) +
        sumN L (fun n =>
          S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
            (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) +
        sumN L (fun n =>
          sumN B (fun b => dot D (fun j => c * coef n b * u j) (feat n b))) := by
          rw [hbase]
    _ = sumN L (fun n =>
          S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
            (Xhat_path n) (J_path n) (aux_path n)) +
        sumN L (fun n =>
          S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
            (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)) +
        sumN L (fun n =>
          sumN B (fun b => dot D (fun j => c * coef n b * u j) (feat n b))) := by
          ring

end V0031Cert
