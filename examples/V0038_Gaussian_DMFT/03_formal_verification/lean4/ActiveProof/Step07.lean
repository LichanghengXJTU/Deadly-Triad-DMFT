import DMFTFoundations

noncomputable section

namespace V0038Cert
open DMFTFoundations

/-- Pair-sector part of the collective action, linear in the saddle-point fields. -/
def pairAction (B LH LU LQ H U Q : ℝ) : ℝ :=
  - (B / 2) * LH * H - B * LU * U - (B / 2) * LQ * Q

/-- The condition-sector contribution with fixed conditioned values. -/
def acAction (B LH LU LQ h r Fsq : ℝ) : ℝ :=
  (B / 2) * LH * h + B * LU * r + (B / 2) * LQ * Fsq

/-- The causal trajectory contribution; `g` is the causal switch. -/
def trajAction (B dLH dLU dLQ H U Q h r Fsq : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  B * dLH * (H - h) * g t + 2 * B * dLU * (U - r) * g t
    + B * dLQ * (Q - Fsq) * g t

/-- The coefficient obtained by differentiating the total action at `t = 0`. -/
def causalVariation (B dLH dLU dLQ H U Q h r Fsq : ℝ) : ℝ :=
  (-(B / 2) * dLH * H - B * dLU * U - (B / 2) * dLQ * Q)
    + ((B / 2) * dLH * h + B * dLU * r + (B / 2) * dLQ * Fsq)
    + (B * dLH * (H - h) + 2 * B * dLU * (U - r) + B * dLQ * (Q - Fsq))

/-- The self-consistency variation appearing in Step 7. -/
def selfConsistencyVariation (B dLH dLU dLQ H U Q h r Fsq : ℝ) : ℝ :=
  (B / 2) * dLH * (H - h) + B * dLU * (U - r) + (B / 2) * dLQ * (Q - Fsq)

/-- The coefficient multiplying the causal switch in the trajectory term. -/
def trajectoryCoefficient (B dLH dLU dLQ H U Q h r Fsq : ℝ) : ℝ :=
  B * dLH * (H - h) + 2 * B * dLU * (U - r) + B * dLQ * (Q - Fsq)

/-- The collective pair action before the saddle-point reduction. -/
def S_collective_pair (B LH LU LQ H U Q : ℝ) : ℝ :=
  pairAction B LH LU LQ H U Q

theorem v0038_step07_causal_saddle_reduction
    (B LH LU LQ dLH dLU dLQ H U Q h r Fsq : ℝ)
    (g : ℝ → ℝ) (t : ℝ) :
    causalVariation B dLH dLU dLQ H U Q h r Fsq
        = selfConsistencyVariation B dLH dLU dLQ H U Q h r Fsq
      ∧ (pairAction B (LH + t * dLH) (LU + t * dLU) (LQ + t * dLQ) H U Q
          + acAction B (LH + t * dLH) (LU + t * dLU) (LQ + t * dLQ) h r Fsq
          + trajAction B dLH dLU dLQ H U Q h r Fsq g t
        = pairAction B LH LU LQ H U Q
          + acAction B LH LU LQ h r Fsq
          + t * selfConsistencyVariation B dLH dLU dLQ H U Q h r Fsq
          + (g t - t) * trajectoryCoefficient B dLH dLU dLQ H U Q h r Fsq)
      ∧ ((LH = 0 ∧ LU = 0 ∧ LQ = 0) →
          S_collective_pair B LH LU LQ H U Q = 0)
      ∧ (g 0 = 0 →
          trajAction B dLH dLU dLQ H U Q h r Fsq g 0 = 0) := by
  constructor
  · unfold causalVariation selfConsistencyVariation
    ring_nf
  constructor
  · unfold pairAction acAction trajAction selfConsistencyVariation trajectoryCoefficient
    ring_nf
  constructor
  · intro hzero
    rcases hzero with ⟨hLH, hLU, hLQ⟩
    unfold S_collective_pair pairAction
    rw [hLH, hLU, hLQ]
    ring_nf
  · intro hg
    unfold trajAction
    rw [hg]
    ring_nf

end V0038Cert
end
