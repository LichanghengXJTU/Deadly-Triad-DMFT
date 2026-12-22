import DMFTFoundations

noncomputable section

namespace V0101Cert

open DMFTFoundations

theorem v0101_ngq_step04_trace_36_term_expansion
    (N M : ℕ) (KB : KernelBlocks)
    (cw yD inv_sN gamma cpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (kc ka Fcur rho Delta R sig_pi eps : ℝ)
    (hrho_pos : 0 < rho)
    (hrho_le : rho ≤ (1 - eps)⁻¹)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    S_GA_compact_LHS N M KB cw
      (kc * Fcur * rho * Delta) yD inv_sN gamma cpi
      (ka * Fcur * rho * Delta * R / (sig_pi ^ 2)) cmu Fmu ytau inv_sM
      w_R X Xhat =
    S_GA_expanded_RHS N M KB cw
      (kc * Fcur * rho * Delta) yD inv_sN gamma cpi
      (ka * Fcur * rho * Delta * R / (sig_pi ^ 2)) cmu Fmu ytau inv_sM
      w_R X Xhat := by
  exact eq10_post_feature_average_36_term_expansion N M KB cw
    (kc * Fcur * rho * Delta) yD inv_sN gamma cpi
    (ka * Fcur * rho * Delta * R / (sig_pi ^ 2)) cmu Fmu ytau inv_sM
    w_R X Xhat hsym_pp hsym_ss

end V0101Cert
