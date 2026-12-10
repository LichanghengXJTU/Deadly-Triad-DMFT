import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

theorem v0032_ngq_step01_markov_trace_fgf
    (p0 p1 p00 p11 : ℝ) (hp : p0 + p1 = 1)
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M B : ℕ) (X_traj : Omega → ℕ → Param3) :
    (((p0 * p00 + p1 * (1 - p11)) + (p0 * (1 - p00) + p1 * p11) = p0 + p1) ∧
     ((p0 * p00 + p1 * (1 - p11)) + (p0 * (1 - p00) + p1 * p11) = 1)) ∧
    FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ := by
  constructor
  · constructor
    · ring
    · calc
        (p0 * p00 + p1 * (1 - p11)) + (p0 * (1 - p00) + p1 * p11)
            = p0 + p1 := by ring
        _ = 1 := hp
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0032Cert
