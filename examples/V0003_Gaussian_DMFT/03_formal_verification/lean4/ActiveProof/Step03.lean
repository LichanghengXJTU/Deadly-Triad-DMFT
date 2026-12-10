import DMFTFoundations

noncomputable section

namespace V0003Cert

open DMFTFoundations

theorem v0003_step03_multi_iteration_fourier_split
    (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB) (s_of s_next_of : ℕ → ℕ → ℕ)
    (c_extra : ℝ) (u_extra : Vec) (coef_extra : ℕ → ℝ) (feat_extra : ℕ → Vec) :
    sumN L (fun n =>
        S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
          (s_of n) (s_next_of n)) +
      dot N u_extra (fun j => c_extra * sumN B (fun b => coef_extra b * feat_extra b j)) =
    (sumN L (fun n =>
        S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
          (Xhat_path n) (J_path n) (aux_path n)) +
      sumN L (fun n =>
        S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
          (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) +
      sumN B (fun b => dot N (fun j => c_extra * coef_extra b * u_extra j) (feat_extra b)) := by
  rw [eq07b_multi_iteration_fourier_split L N M B gamma b_mu cw cpi cmu phi psi w_R X_path Xhat_path J_path aux_path s_of s_next_of]
  rw [dot_sumN_swap N B c_extra u_extra coef_extra feat_extra]

end V0003Cert
