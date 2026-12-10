import DMFTFoundations

noncomputable section

namespace V0004Cert

open DMFTFoundations

theorem v0004_step03_multi_iteration_fourier_split
    (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ)
    (c : ℝ) (u : Vec) (coef : ℕ → ℕ → ℝ) (feat : ℕ → ℕ → Vec) :
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (aux_path n) (s_of n) (s_next_of n)
      + dot N u (fun j => c * sumN B (fun b => coef n b * feat n b j))) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n))
    + sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))
    + sumN L (fun n =>
      sumN B (fun b => dot N (fun j => c * coef n b * u j) (feat n b))) := by
  let A : ℕ → ℝ := fun n =>
    S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
      (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
      (aux_path n) (s_of n) (s_next_of n)
  let E : ℕ → ℝ := fun n =>
    dot N u (fun j => c * sumN B (fun b => coef n b * feat n b j))
  let K : ℕ → ℝ := fun n =>
    S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
      (Xhat_path n) (J_path n) (aux_path n)
  let F : ℕ → ℝ := fun n =>
    S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
      (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)
  let G : ℕ → ℝ := fun n =>
    sumN B (fun b => dot N (fun j => c * coef n b * u j) (feat n b))
  change sumN L (fun n => A n + E n) = sumN L K + sumN L F + sumN L G
  have hsplit : sumN L (fun n => A n + E n) = sumN L A + sumN L E :=
    sumN_plus L A E
  have hbase : sumN L A = sumN L K + sumN L F :=
    eq07b_multi_iteration_fourier_split L N M B gamma b_mu cw cpi cmu
      phi psi w_R X_path Xhat_path J_path aux_path s_of s_next_of
  have hextra : sumN L E = sumN L G := by
    apply sumN_ext
    intro n hn
    change dot N u (fun j => c * sumN B (fun b => coef n b * feat n b j))
      = sumN B (fun b => dot N (fun j => c * coef n b * u j) (feat n b))
    exact dot_sumN_swap N B c u (coef n) (feat n)
  calc
    sumN L (fun n => A n + E n) = sumN L A + sumN L E := hsplit
    _ = (sumN L K + sumN L F) + sumN L E := by
          exact congrArg (fun x => x + sumN L E) hbase
    _ = (sumN L K + sumN L F) + sumN L G := by
          exact congrArg (fun x => (sumN L K + sumN L F) + x) hextra

end V0004Cert

end
