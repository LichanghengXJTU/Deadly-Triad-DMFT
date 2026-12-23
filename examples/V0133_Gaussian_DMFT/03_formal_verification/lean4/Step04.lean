import DMFTFoundations

noncomputable section

namespace V0133Cert

open DMFTFoundations

theorem v0133_step04_gaussian_bilinear_expansion
    (N M D K_dim : ℕ)
    (KB : KernelBlocks)
    (L_mat : Mat)
    (q : Vec)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec)
    (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    (-(1 / 2 : ℝ) *
        sumN K_dim (fun k =>
          (sumN D (fun i => L_mat i k * q i)) ^ 2) =
      -(1 / 2 : ℝ) *
        quad_form D (mat_mul_gram D K_dim L_mat) q) ∧
    (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
        w_R X Xhat =
      S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
        w_R X Xhat) := by
  constructor
  · exact eq08_gaussian_factor_quadratic_identity D K_dim L_mat q
  · exact eq10_post_feature_average_36_term_expansion
      N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
      w_R X Xhat hsym_pp hsym_ss

end V0133Cert
