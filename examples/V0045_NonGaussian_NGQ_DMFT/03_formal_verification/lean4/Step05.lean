import DMFTFoundations

noncomputable section

namespace V0045Cert

open DMFTFoundations

theorem v0045_ngq_step05_trace_Q_parameters
    (B : ℕ) (delta : Mat)
    (kcv kav aw api F : ℕ → ℝ) :
    (blin B B delta (fun b => kcv b * aw b) (fun b => kcv b * aw b) =
      sumN B (fun b => sumN B (fun b' =>
        (kcv b * kcv b') * (aw b * delta b b' * aw b')))) ∧
    (blin B B delta (fun b => kav b * F b * api b)
        (fun b => kav b * F b * api b) =
      sumN B (fun b => sumN B (fun b' =>
        (kav b * kav b') *
          ((F b * api b) * delta b b' * (F b' * api b'))))) ∧
    (blin B B delta (fun b => kcv b * aw b)
        (fun b => kav b * F b * api b) =
      sumN B (fun b => sumN B (fun b' =>
        (kcv b * kav b') *
          (aw b * delta b b' * (F b' * api b'))))) ∧
    (sumN B (fun b => (kcv b * aw b) * delta b b * (kcv b * aw b)) =
      sumN B (fun b => (kcv b ^ 2) * (aw b * delta b b * aw b))) ∧
    (sumN B (fun b =>
        (kav b * F b * api b) * delta b b * (kav b * F b * api b)) =
      sumN B (fun b => (kav b ^ 2) *
        ((F b * api b) * delta b b * (F b * api b)))) ∧
    (sumN B (fun b =>
        (kcv b * aw b) * delta b b * (kav b * F b * api b)) =
      sumN B (fun b => (kcv b * kav b) *
        (aw b * delta b b * (F b * api b)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold blin
    apply sumN_ext
    intro i hi
    apply sumN_ext
    intro j hj
    ring
  · unfold blin
    apply sumN_ext
    intro i hi
    apply sumN_ext
    intro j hj
    ring
  · unfold blin
    apply sumN_ext
    intro i hi
    apply sumN_ext
    intro j hj
    ring
  · apply sumN_ext
    intro i hi
    ring
  · apply sumN_ext
    intro i hi
    ring
  · apply sumN_ext
    intro i hi
    ring

end V0045Cert
