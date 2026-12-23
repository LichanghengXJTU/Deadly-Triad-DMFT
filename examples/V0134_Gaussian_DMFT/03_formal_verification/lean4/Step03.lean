import DMFTFoundations

noncomputable section

namespace V0134Cert

open DMFTFoundations

theorem v0134_step03_multi_iteration_fourier_split
    (L N M B : ℕ)
    (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec)
    (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ) :
    sumN L
      (fun n =>
        S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
          (phi n) (psi n) w_R
          (X_path n) (X_path (n + 1))
          (Xhat_path n) (J_path n)
          (aux_path n) (s_of n) (s_next_of n)) =
    sumN L
      (fun n =>
        S_kin_src_aux_step N M B b_mu
          (X_path n) (X_path (n + 1))
          (Xhat_path n) (J_path n)
          (aux_path n)) +
    sumN L
      (fun n =>
        S_feature_linear_step N M B gamma cw cpi cmu
          (phi n) (psi n) w_R
          (X_path n) (Xhat_path n)
          (aux_path n) (s_of n) (s_next_of n)) := by
  exact eq07b_multi_iteration_fourier_split L N M B gamma b_mu cw cpi cmu
    phi psi w_R X_path Xhat_path J_path aux_path s_of s_next_of

end V0134Cert
