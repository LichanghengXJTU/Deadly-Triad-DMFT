import DMFTFoundations

noncomputable section

namespace V0037Cert

open DMFTFoundations

theorem v0037_step04_gaussian_bilinear_expansion
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat := by
  have hgauss := eq08_gaussian_factor_quadratic_identity N 1 (fun _ _ => (0 : ℝ)) w_R
  exact eq10_post_feature_average_36_term_expansion N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat hsym_pp hsym_ss

end V0037Cert
