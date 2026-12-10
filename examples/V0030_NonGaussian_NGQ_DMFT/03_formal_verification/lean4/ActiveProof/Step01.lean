import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step01_markov_trace_fgf
    (p0 p1 p00 p11 : ℝ)
    {Omega : Type*}
    (E : NormExpectation Omega)
    (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3) :
    (p0 * p00 + p1 * (1 - p11) + (p0 * (1 - p00) + p1 * p11) = p0 + p1) ∧
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
  constructor
  · ring
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0030Cert
