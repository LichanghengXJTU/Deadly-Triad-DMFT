import DMFTFoundations

noncomputable section

namespace V0014Cert

open DMFTFoundations

theorem v0014_step03_multi_iteration_fourier_split
    (L N M B D : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ)
    (coef : ℕ → ℕ → ℝ) (feat : ℕ → ℕ → Vec) :
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n)
        (s_of n) (s_next_of n)
      + dot D w_R (fun j => cw * sumN B (fun b => coef n b * feat n b j))) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n))
    + sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (Xhat_path n)
        (aux_path n) (s_of n) (s_next_of n))
    + sumN L (fun n =>
      sumN B (fun b => dot D (fun j => cw * coef n b * w_R j) (feat n b))) := by
  rw [sumN_plus]
  rw [eq07b_multi_iteration_fourier_split]
  have hdot :
      sumN L (fun n =>
        dot D w_R (fun j => cw * sumN B (fun b => coef n b * feat n b j))) =
      sumN L (fun n =>
        sumN B (fun b => dot D (fun j => cw * coef n b * w_R j) (feat n b))) := by
    apply sumN_ext
    intro n _hn
    exact dot_sumN_swap D B cw w_R (fun b => coef n b) (fun b => feat n b)
  rw [hdot]

end V0014Cert
