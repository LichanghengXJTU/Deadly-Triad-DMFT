import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

theorem v0034_ngq_step01_markov_trace_fgf
    (p0 p1 p00 p11 : ℝ)
    (Ω : Type*)
    (E : NormExpectation Ω)
    (L N M : ℕ)
    (X_traj : Ω → ℕ → Param3) :
    (p00 + (1 - p00) = (1 : ℝ)) ∧
    ((1 - p11) + p11 = (1 : ℝ)) ∧
    (p0 * p00 + p1 * (1 - p11) + (p0 * (1 - p00) + p1 * p11) = p0 + p1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · ring
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0034Cert
