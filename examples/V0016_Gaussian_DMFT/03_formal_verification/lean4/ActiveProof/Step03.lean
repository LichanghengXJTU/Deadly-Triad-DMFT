import DMFTFoundations
noncomputable section
namespace V0016Cert
open DMFTFoundations

theorem v0016_step03_multi_iteration_fourier_split
    (L N M B D : ℕ) (gamma b_mu cw cpi cmu c_eta : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R eta_R : Vec)
    (eta_coef : ℕ → ℝ) (psi_eta : ℕ → Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ) :
    (sumN L (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (aux_path n) (s_of n) (s_next_of n)) +
      dot D eta_R (fun j => c_eta * sumN B (fun b => eta_coef b * psi_eta b j))) =
    ((sumN L (fun n => S_kin_src_aux_step N M B b_mu
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)) +
      sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu
        (phi n) (psi n) w_R
        (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) +
      sumN B (fun b => dot D (fun j => c_eta * eta_coef b * eta_R j) (psi_eta b))) := by
  calc
    (sumN L (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (aux_path n) (s_of n) (s_next_of n)) +
      dot D eta_R (fun j => c_eta * sumN B (fun b => eta_coef b * psi_eta b j)))
        = ((sumN L (fun n => S_kin_src_aux_step N M B b_mu
              (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)) +
            sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu
              (phi n) (psi n) w_R
              (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) +
          dot D eta_R (fun j => c_eta * sumN B (fun b => eta_coef b * psi_eta b j))) := by
          exact congrArg
            (fun z : ℝ => z + dot D eta_R (fun j => c_eta * sumN B (fun b => eta_coef b * psi_eta b j)))
            (eq07b_multi_iteration_fourier_split L N M B gamma b_mu cw cpi cmu
              phi psi w_R X_path Xhat_path J_path aux_path s_of s_next_of)
    _ = ((sumN L (fun n => S_kin_src_aux_step N M B b_mu
              (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)) +
            sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu
              (phi n) (psi n) w_R
              (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) +
          sumN B (fun b => dot D (fun j => c_eta * eta_coef b * eta_R j) (psi_eta b))) := by
          exact congrArg
            (fun z : ℝ => ((sumN L (fun n => S_kin_src_aux_step N M B b_mu
              (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)) +
              sumN L (fun n => S_feature_linear_step N M B gamma cw cpi cmu
                (phi n) (psi n) w_R
                (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) + z))
            (dot_sumN_swap D B c_eta eta_R eta_coef psi_eta)

end V0016Cert
