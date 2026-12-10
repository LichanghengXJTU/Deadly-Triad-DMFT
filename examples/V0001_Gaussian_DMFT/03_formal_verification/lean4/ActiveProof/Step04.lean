import DMFTFoundations

noncomputable section

namespace V0001Cert

open DMFTFoundations

theorem v0001_step04_gaussian_bilinear_expansion
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (g K J : ℝ) (hK : K ≠ 0)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    ((-(g ^ 2) / (2 * K) - J * g),
      S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) =
    ((-((g + K * J) ^ 2) / (2 * K) + (1 / 2) * K * J ^ 2),
      S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) := by
  have hgauss :
      (-(g ^ 2) / (2 * K) - J * g) =
      (-((g + K * J) ^ 2) / (2 * K) + (1 / 2) * K * J ^ 2) := by
    have hden : (2 * K) ≠ 0 := by
      intro hzero
      apply hK
      exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
    field_simp [hden]
    ring
  have hbilinear :
      S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat := by
    exact eq10_post_feature_average_36_term_expansion N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat hsym_pp hsym_ss
  rw [hgauss, hbilinear]

end V0001Cert
