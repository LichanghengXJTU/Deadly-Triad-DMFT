import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step01_markov_trace_fgf
    {Omega : Type*} (E : NormExpectation Omega) (L N M : Nat)
    (X_traj : Omega -> Nat -> Param3) (p0 p1 p00 p11 : Real) :
    p0 * p00 + p1 * (1 - p11) +
        (p0 * (1 - p00) + p1 * p11) = p0 + p1 /\
    FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) := by
  constructor
  · ring
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

end V0040Cert
