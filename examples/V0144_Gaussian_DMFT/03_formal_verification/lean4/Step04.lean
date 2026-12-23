import DMFTFoundations

noncomputable section

namespace V0144Cert

open DMFTFoundations

def step04_toParam3 (P : Param4) : Param3 :=
  { p_w := P.p4_w, p_pi := P.p4_pi, p_mu := P.p4_mu }

theorem v0144_step04_gaussian_bilinear_expansion
    (D K_dim N M : ℕ) (L_mat : Mat)
    (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param4)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    (-(1 / 2) * sumN K_dim
        (fun k => (sumN D (fun i => L_mat i k * X.p4_aux i)) ^ 2) =
      -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) X.p4_aux) ∧
    (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
        w_R (step04_toParam3 X) (step04_toParam3 Xhat) =
      S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
        w_R (step04_toParam3 X) (step04_toParam3 Xhat)) := by
  constructor
  · exact eq08_gaussian_factor_quadratic_identity D K_dim L_mat X.p4_aux
  · exact eq10_post_feature_average_36_term_expansion N M KB cw Fw yD inv_sN gamma cpi
      Fpi cmu Fmu ytau inv_sM w_R (step04_toParam3 X) (step04_toParam3 Xhat)
      hsym_pp hsym_ss

end V0144Cert

end
