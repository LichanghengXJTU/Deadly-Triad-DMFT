import DMFTFoundations
noncomputable section
namespace V0008Cert
open DMFTFoundations

theorem v0008_step03_multi_iteration_fourier_split
    (L N M B D : ℕ) (gamma b_mu cw cpi cmu c_cur : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ)
    (u_cur : Vec) (coef_path : ℕ → ℕ → ℝ) (feat_path : ℕ → ℕ → Vec) :
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        (s_of n) (s_next_of n) +
      dot D u_cur (fun j => c_cur * sumN B (fun b => coef_path n b * feat_path n b j))) =
    (sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n)) +
     sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) +
    sumN L (fun n =>
      sumN B (fun b =>
        dot D (fun j => c_cur * coef_path n b * u_cur j) (feat_path n b))) := by
  rw [sumN_plus]
  rw [eq07b_multi_iteration_fourier_split L N M B gamma b_mu cw cpi cmu phi psi w_R
      X_path Xhat_path J_path aux_path s_of s_next_of]
  have hswap :
      sumN L (fun n =>
        dot D u_cur (fun j => c_cur * sumN B (fun b => coef_path n b * feat_path n b j))) =
      sumN L (fun n =>
        sumN B (fun b =>
          dot D (fun j => c_cur * coef_path n b * u_cur j) (feat_path n b))) := by
    apply sumN_ext
    intro n hn
    exact dot_sumN_swap D B c_cur u_cur (coef_path n) (feat_path n)
  rw [hswap]

end V0008Cert
end
