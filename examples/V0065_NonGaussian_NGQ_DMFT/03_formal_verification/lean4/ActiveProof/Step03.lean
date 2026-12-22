import DMFTFoundations

noncomputable section

namespace V0065Cert

open DMFTFoundations

theorem v0065_ngq_step03_fourier_trace_split
    (L N M D4 B : ℕ)
    (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ)
    (phi psi feat4 : ℕ → ℕ → Vec)
    (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param4)
    (aux_path : ℕ → AuxFieldsB)
    (F4_path fl4_path fhat4_path : ℕ → ℕ → ℝ)
    (s_of s_next_of s4_of : ℕ → ℕ → ℕ) :
    sumN L
      (fun n =>
        S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
          (phi n) (psi n) (feat4 n) w_R
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
          (F4_path n) (fl4_path n) (fhat4_path n)
          (s_of n) (s_next_of n) (s4_of n)) =
    sumN L
      (fun n =>
        S_kin_4sec_step N M D4 B b_mu b_aux4
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
          (fl4_path n) (fhat4_path n)) +
    sumN L
      (fun n =>
        S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
          (phi n) (psi n) (feat4 n) w_R
          (X_path n) (Xhat_path n) (aux_path n)
          (F4_path n) (fhat4_path n)
          (s_of n) (s_next_of n) (s4_of n)) := by
  exact eq41_multi_iteration_fourier_4sec_split
    L N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
    phi psi feat4 w_R
    X_path Xhat_path J_path aux_path
    F4_path fl4_path fhat4_path
    s_of s_next_of s4_of

end V0065Cert
