import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

def Step04_proj3 (X : Param4) : Param3 :=
  { p_w := X.p4_w, p_pi := X.p4_pi, p_mu := X.p4_mu }

def Step04_trace_coupling (M B : ℕ) (X Xhat : Param4) (w_R : Vec) : ℝ :=
  (dot M X.p4_aux w_R + dot M Xhat.p4_aux w_R) / (B : ℝ)

theorem v0040_ngq_step04_trace_36_term_expansion
    (N M B : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param4)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    S_GA_compact_LHS N M KB
      (cw + Step04_trace_coupling M B X Xhat w_R)
      Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
      (Step04_proj3 X) (Step04_proj3 Xhat) =
    S_GA_expanded_RHS N M KB
      (cw + Step04_trace_coupling M B X Xhat w_R)
      Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
      (Step04_proj3 X) (Step04_proj3 Xhat) := by
  exact eq10_post_feature_average_36_term_expansion
    N M KB
    (cw + Step04_trace_coupling M B X Xhat w_R)
    Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM
    w_R (Step04_proj3 X) (Step04_proj3 Xhat)
    hsym_pp hsym_ss

end V0040Cert

end
