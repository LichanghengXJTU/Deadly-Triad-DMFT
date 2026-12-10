import DMFTFoundations

noncomputable section

namespace V0017Cert

open DMFTFoundations

set_option maxHeartbeats 800000

theorem v0017_step03_multi_iteration_fourier_split
    (L N M B : ℕ) (gamma b_mu cw cpi cmu c_mu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3) (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ) (coefmu : ℕ → ℝ) (featmu : ℕ → Vec) :
    sumN L (fun n =>
        S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n)
        + dot N ((Xhat_path n).p_mu)
            (fun j => c_mu * sumN B (fun b => coefmu b * featmu b j)))
      = sumN L (fun n =>
          S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        + sumN B (fun b => dot N (fun j => c_mu * coefmu b * ((Xhat_path n).p_mu j)) (featmu b)))
        + sumN L (fun n =>
          S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
            (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)) := by
  have h1 :
      sumN L (fun n =>
        S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n))
      = sumN L (fun n =>
          S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n))
        + sumN L (fun n =>
          S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
            (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)) :=
    eq07b_multi_iteration_fourier_split L N M B gamma b_mu cw cpi cmu
      phi psi w_R X_path Xhat_path J_path aux_path s_of s_next_of
  have h2 :
      sumN L (fun n => dot N ((Xhat_path n).p_mu)
        (fun j => c_mu * sumN B (fun b => coefmu b * featmu b j)))
      = sumN L (fun n => sumN B (fun b =>
          dot N (fun j => c_mu * coefmu b * ((Xhat_path n).p_mu j)) (featmu b))) := by
    apply sumN_ext
    intro n _
    exact dot_sumN_swap N B c_mu ((Xhat_path n).p_mu) coefmu featmu
  calc
    sumN L (fun n =>
        S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n)
        + dot N ((Xhat_path n).p_mu)
            (fun j => c_mu * sumN B (fun b => coefmu b * featmu b j)))
        = sumN L (fun n =>
            S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
              (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n))
          + sumN L (fun n => dot N ((Xhat_path n).p_mu)
              (fun j => c_mu * sumN B (fun b => coefmu b * featmu b j))) :=
          sumN_plus L
            (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
              (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n))
            (fun n => dot N ((Xhat_path n).p_mu)
              (fun j => c_mu * sumN B (fun b => coefmu b * featmu b j)))
    _ = (sumN L (fun n =>
            S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n))
          + sumN L (fun n =>
            S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
              (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)))
          + sumN L (fun n => dot N ((Xhat_path n).p_mu)
              (fun j => c_mu * sumN B (fun b => coefmu b * featmu b j))) :=
          congrArg
            (fun x => x + sumN L (fun n => dot N ((Xhat_path n).p_mu)
              (fun j => c_mu * sumN B (fun b => coefmu b * featmu b j))))
            h1
    _ = (sumN L (fun n =>
            S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n))
          + sumN L (fun n =>
            S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
              (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)))
          + sumN L (fun n => sumN B (fun b =>
              dot N (fun j => c_mu * coefmu b * ((Xhat_path n).p_mu j)) (featmu b))) :=
          congrArg
            (fun x => (sumN L (fun n =>
                S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n))
              + sumN L (fun n =>
                S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
                  (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) + x)
            h2
    _ = (sumN L (fun n =>
            S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n))
          + sumN L (fun n => sumN B (fun b =>
              dot N (fun j => c_mu * coefmu b * ((Xhat_path n).p_mu j)) (featmu b))))
          + sumN L (fun n =>
            S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
              (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)) := by
          ring
    _ = sumN L (fun n =>
          S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        + sumN B (fun b => dot N (fun j => c_mu * coefmu b * ((Xhat_path n).p_mu j)) (featmu b)))
        + sumN L (fun n =>
          S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
            (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)) :=
          congrArg
            (fun x => x + sumN L (fun n =>
              S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
                (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)))
            (sumN_plus L
              (fun n => S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n))
              (fun n => sumN B (fun b =>
                dot N (fun j => c_mu * coefmu b * ((Xhat_path n).p_mu j)) (featmu b)))).symm

end V0017Cert
