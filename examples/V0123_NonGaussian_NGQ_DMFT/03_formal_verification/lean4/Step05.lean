import DMFTFoundations

noncomputable section

namespace V0123Cert

open DMFTFoundations

theorem v0123_ngq_step05_trace_Q_parameters
    (B : ℕ) (K : Mat) (kc ka aw ap : Vec) :
    let cw : Vec := fun b => kc b * aw b
    let ca : Vec := fun b => ka b * ap b
    let Qww : ℝ := blin B B K cw cw
    let Qpi : ℝ := blin B B K ca ca
    let Qwp : ℝ := blin B B K cw ca
    Qww = sumN B (fun b => sumN B (fun b' => (kc b * kc b') * (aw b * aw b') * K b b')) ∧
    Qpi = sumN B (fun b => sumN B (fun b' => (ka b * ka b') * (ap b * ap b') * K b b')) ∧
    Qwp = sumN B (fun b => sumN B (fun b' => (kc b * ka b') * (aw b * ap b') * K b b')) ∧
    (Qww + Qpi + 2 * Qwp) =
      sumN B (fun b => sumN B (fun b' =>
        K b b' * ((kc b * aw b) * (kc b' * aw b') +
          2 * (kc b * aw b) * (ka b' * ap b') +
          (ka b * ap b) * (ka b' * ap b')))) ∧
    sumN B (fun b => K b b *
        ((kc b) ^ 2 * (aw b) ^ 2 +
         2 * (kc b * ka b) * (aw b * ap b) +
         (ka b) ^ 2 * (ap b) ^ 2)) =
      sumN B (fun b => K b b * (kc b * aw b + ka b * ap b) ^ 2) := by
  dsimp only
  have hww : blin B B K (fun b => kc b * aw b) (fun b => kc b * aw b)
      = sumN B (fun b => sumN B (fun b' => (kc b * kc b') * (aw b * aw b') * K b b')) := by
    unfold blin
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro b' hb'
    dsimp only
    ring
  have hpp : blin B B K (fun b => ka b * ap b) (fun b => ka b * ap b)
      = sumN B (fun b => sumN B (fun b' => (ka b * ka b') * (ap b * ap b') * K b b')) := by
    unfold blin
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro b' hb'
    dsimp only
    ring
  have hwp : blin B B K (fun b => kc b * aw b) (fun b => ka b * ap b)
      = sumN B (fun b => sumN B (fun b' => (kc b * ka b') * (aw b * ap b') * K b b')) := by
    unfold blin
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro b' hb'
    dsimp only
    ring
  refine ⟨hww, hpp, hwp, ?_, ?_⟩
  · rw [hww, hpp, hwp]
    have hlin : ∀ (f g h : ℕ → ℝ),
        sumN B f + sumN B g + 2 * sumN B h =
          sumN B (fun i => f i + g i + 2 * h i) := by
      intro f g h
      rw [← sumN_plus, ← sumN_scale_l, ← sumN_plus]
    let fA : ℕ → ℝ := fun b =>
      sumN B (fun b' => (kc b * kc b') * (aw b * aw b') * K b b')
    let fC : ℕ → ℝ := fun b =>
      sumN B (fun b' => (ka b * ka b') * (ap b * ap b') * K b b')
    let fD : ℕ → ℝ := fun b =>
      sumN B (fun b' => (kc b * ka b') * (aw b * ap b') * K b b')
    calc
      sumN B fA + sumN B fC + 2 * sumN B fD
          = sumN B (fun b => fA b + fC b + 2 * fD b) := hlin fA fC fD
      _ = sumN B (fun b => sumN B (fun b' =>
            (kc b * kc b') * (aw b * aw b') * K b b' +
            (ka b * ka b') * (ap b * ap b') * K b b' +
            2 * ((kc b * ka b') * (aw b * ap b') * K b b'))) := by
            apply sumN_ext
            intro b hb
            exact hlin
              (fun b' => (kc b * kc b') * (aw b * aw b') * K b b')
              (fun b' => (ka b * ka b') * (ap b * ap b') * K b b')
              (fun b' => (kc b * ka b') * (aw b * ap b') * K b b')
      _ = sumN B (fun b => sumN B (fun b' =>
            K b b' * ((kc b * aw b) * (kc b' * aw b') +
              2 * (kc b * aw b) * (ka b' * ap b') +
              (ka b * ap b) * (ka b' * ap b')))) := by
            apply sumN_ext
            intro b hb
            apply sumN_ext
            intro b' hb'
            ring
  · apply sumN_ext
    intro b hb
    ring

end V0123Cert
