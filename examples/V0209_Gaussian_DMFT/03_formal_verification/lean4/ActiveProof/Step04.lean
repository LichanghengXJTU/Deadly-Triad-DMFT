import DMFTFoundations

noncomputable section

namespace V0209Cert

open DMFTFoundations

theorem v0209_step04_gaussian_bilinear_expansion
    (D K_dim N M : ℕ) (L_mat : Mat) (q : Vec)
    (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    -(1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
      -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q ∧
    S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      w_R X Xhat := by
  have h08 :
      -(1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
        -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q :=
    eq08_gaussian_factor_quadratic_identity D K_dim L_mat q
  have h10 :
      S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
        w_R X Xhat =
      S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
        w_R X Xhat :=
    eq10_post_feature_average_36_term_expansion N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      w_R X Xhat hsym_pp hsym_ss
  exact ⟨h08, h10⟩

end V0209Cert
