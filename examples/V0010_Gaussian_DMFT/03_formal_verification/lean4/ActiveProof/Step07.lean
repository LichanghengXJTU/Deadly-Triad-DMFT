import DMFTFoundations

noncomputable section

namespace V0010Cert
open DMFTFoundations

def S_collective_pair (B H h : ℝ) : ℝ :=
  (B / 4) * (H - h) ^ 2

def Vw0 (s phi11 phi12 phi21 phi22 cw1 cw2 : ℝ) : ℝ :=
  (1 / s) * (phi11 * ((1 / s) * (phi11 * cw1 + phi21 * cw2)) +
    phi12 * ((1 / s) * (phi12 * cw1 + phi22 * cw2)))

def Kc0 (s phi11 phi12 phi21 phi22 cw1 cw2 : ℝ) : ℝ :=
  (1 / s) * (1 / s) *
    ((phi11 * phi11 + phi12 * phi12) * cw1 +
      (phi11 * phi21 + phi12 * phi22) * cw2)

def Vw1 (s phi11 phi12 phi21 phi22 cw1 cw2 : ℝ) : ℝ :=
  (1 / s) * (phi21 * ((1 / s) * (phi11 * cw1 + phi21 * cw2)) +
    phi22 * ((1 / s) * (phi12 * cw1 + phi22 * cw2)))

def Kc1 (s phi11 phi12 phi21 phi22 cw1 cw2 : ℝ) : ℝ :=
  (1 / s) * (1 / s) *
    ((phi21 * phi11 + phi22 * phi12) * cw1 +
      (phi21 * phi21 + phi22 * phi22) * cw2)

theorem v0010_step07_causal_saddle_reduction
    (B h s phi11 phi12 phi21 phi22 cw1 cw2 : ℝ)
    (hs : s ≠ 0) :
    S_collective_pair B h h = 0 ∧
    Vw0 s phi11 phi12 phi21 phi22 cw1 cw2 =
      Kc0 s phi11 phi12 phi21 phi22 cw1 cw2 ∧
    Vw1 s phi11 phi12 phi21 phi22 cw1 cw2 =
      Kc1 s phi11 phi12 phi21 phi22 cw1 cw2 := by
  constructor
  · unfold S_collective_pair
    ring
  · constructor
    · unfold Vw0 Kc0
      field_simp [hs]
      ring
    · unfold Vw1 Kc1
      field_simp [hs]
      ring

end V0010Cert
