import DMFTFoundations

noncomputable section

namespace V0022Cert

open DMFTFoundations

theorem v0022_step03_multi_iteration_fourier_split
    (L N M B D : ℕ) (gamma b_mu cw cpi cmu c : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R u : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ)
    (coef : ℕ → ℝ) (feat : ℕ → Vec) :
    (sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        (s_of n) (s_next_of n)) +
      dot D u (fun j => c * sumN B (fun b => coef b * feat b j))) =
    (sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n)
        (J_path n) (aux_path n)) +
      sumN L (fun n =>
        S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
          (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) +
      sumN B (fun b => dot D (fun j => c * coef b * u j) (feat b)) := by
  rw [eq07b_multi_iteration_fourier_split]
  rw [dot_sumN_swap D B c u coef feat]

end V0022Cert
end
