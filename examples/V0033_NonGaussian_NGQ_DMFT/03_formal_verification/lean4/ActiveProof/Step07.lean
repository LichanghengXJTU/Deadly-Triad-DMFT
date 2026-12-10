import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

def step07_kernelSpan (K : Mat) (cw : Vec) : Vec :=
  fun i => cw 0 * K i 0 + cw 1 * K i 1

def step07_traceEnergy (d : Vec) : ℝ :=
  d 0 * d 0 + d 1 * d 1

theorem v0033_ngq_step07_kernel_span_projection
    (Kphi : Mat) (cw : Vec) :
    (step07_kernelSpan Kphi cw =
        fun i => Kphi i 0 * cw 0 + Kphi i 1 * cw 1) ∧
      step07_traceEnergy
        (fun i => step07_kernelSpan Kphi cw i -
          (Kphi i 0 * cw 0 + Kphi i 1 * cw 1)) = 0 := by
  constructor
  · funext i
    simp only [step07_kernelSpan]
    ring
  · simp only [step07_traceEnergy, step07_kernelSpan]
    ring

end V0033Cert
