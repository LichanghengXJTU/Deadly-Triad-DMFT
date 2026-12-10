import DMFTFoundations

noncomputable section

namespace V0021Cert

open DMFTFoundations

theorem v0021_step03_multi_iteration_fourier_split
    (L N M B : Nat) (gamma b_mu cw cpi cmu c_extra : Real)
    (phi psi : Nat -> Nat -> Vec) (w_R : Vec)
    (X_path Xhat_path J_path : Nat -> Param3)
    (aux_path : Nat -> AuxFieldsB)
    (s_of s_next_of : Nat -> Nat -> Nat)
    (extraU : Nat -> Vec) (extraCoef : Nat -> Nat -> Real)
    (extraFeat : Nat -> Nat -> Vec) :
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        (s_of n) (s_next_of n) +
      dot N (extraU n)
        (fun j => c_extra * sumN B (fun b => extraCoef n b * extraFeat n b j))) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n)
        (J_path n) (aux_path n)) +
    sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n)) +
    sumN L (fun n =>
      sumN B (fun b =>
        dot N (fun j => c_extra * extraCoef n b * extraU n j) (extraFeat n b))) := by
  have hExtra :
      sumN L (fun n =>
        dot N (extraU n)
          (fun j => c_extra * sumN B (fun b => extraCoef n b * extraFeat n b j))) =
      sumN L (fun n =>
        sumN B (fun b =>
          dot N (fun j => c_extra * extraCoef n b * extraU n j) (extraFeat n b))) := by
    apply sumN_ext
    intro n hn
    exact dot_sumN_swap N B c_extra (extraU n) (extraCoef n) (extraFeat n)
  rw [sumN_plus]
  rw [eq07b_multi_iteration_fourier_split]
  rw [hExtra]

end V0021Cert
