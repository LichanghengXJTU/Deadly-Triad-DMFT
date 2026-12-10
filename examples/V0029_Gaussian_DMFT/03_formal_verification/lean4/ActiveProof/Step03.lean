import DMFTFoundations

noncomputable section

namespace V0029Cert

open DMFTFoundations

theorem v0029_step03_multi_iteration_fourier_split
    (D B L N M : ℕ) (c gamma b_mu cw cpi cmu : ℝ)
    (u : ℕ → Vec) (coef : ℕ → ℕ → ℝ) (feat : ℕ → ℕ → Vec)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ) :
    sumN L
      (fun n =>
        S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
          (phi n) (psi n) w_R
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
          (aux_path n) (s_of n) (s_next_of n) +
        dot D (u n)
          (fun j => c * sumN B (fun b => coef n b * feat n b j))) =
    sumN L
      (fun n =>
        S_kin_src_aux_step N M B b_mu
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
          (aux_path n)) +
    sumN L
      (fun n =>
        S_feature_linear_step N M B gamma cw cpi cmu
          (phi n) (psi n) w_R (X_path n) (Xhat_path n)
          (aux_path n) (s_of n) (s_next_of n)) +
    sumN L
      (fun n =>
        sumN B
          (fun b => dot D
            (fun j => c * coef n b * u n j)
            (feat n b))) := by
  rw [sumN_plus]
  rw [eq07b_multi_iteration_fourier_split L N M B gamma b_mu cw cpi cmu phi psi w_R X_path Xhat_path J_path aux_path s_of s_next_of]
  have h : sumN L
      (fun n =>
        dot D (u n)
          (fun j => c * sumN B (fun b => coef n b * feat n b j))) =
      sumN L
      (fun n =>
        sumN B
          (fun b => dot D
            (fun j => c * coef n b * u n j)
            (feat n b))) := by
    refine sumN_ext L _ _ ?_
    intro n hn
    exact dot_sumN_swap D B c (u n) (coef n) (feat n)
  rw [h]

end V0029Cert
