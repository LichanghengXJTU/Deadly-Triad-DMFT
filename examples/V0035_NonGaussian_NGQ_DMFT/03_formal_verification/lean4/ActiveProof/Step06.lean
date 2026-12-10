import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

private def step06_frob3 (A B : Mat) : ℝ :=
  A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 0 2 * B 0 2 +
  A 1 0 * B 1 0 + A 1 1 * B 1 1 + A 1 2 * B 1 2 +
  A 2 0 * B 2 0 + A 2 1 * B 2 1 + A 2 2 * B 2 2

private def step06_subMat (A B : Mat) : Mat := fun i j => A i j - B i j

private def step06_scaleMat (c : ℝ) (A : Mat) : Mat := fun i j => c * A i j

private def step06_diagVec (kc ka : ℝ) : Vec := fun i => if i = 0 then kc else ka

private def step06_weightedOuter (d u v : Vec) : Mat :=
  fun i j => d i * u i * v j * d j

private lemma step06_frob3_subMat (A X Y : Mat) :
    step06_frob3 A (step06_subMat X Y) =
      step06_frob3 A X - step06_frob3 A Y := by
  unfold step06_frob3 step06_subMat
  ring

private lemma step06_frob3_subMat_scaleMat (A X Y : Mat) (c : ℝ) :
    step06_frob3 A (step06_subMat (step06_scaleMat c X) Y) =
      c * step06_frob3 A X - step06_frob3 A Y := by
  unfold step06_frob3 step06_subMat step06_scaleMat
  ring

theorem v0035_ngq_step06_weighted_macro_split
    (B : ℕ) (hB : (B : ℝ) ≠ 0)
    (kc ka iota : ℝ) (Q Lam : Mat) (Spair : ℝ)
    (V : Vec) (Vb : ℕ → Vec) (Sga : ℕ → ℝ)
    (hV : ∀ i : ℕ, V i = sumN B (fun b : ℕ => Vb b i))
    (hConst : ∀ x : ℝ, sumN B (fun _ : ℕ => (1 / (B : ℝ)) * x) = x)
    (hWeightedSum :
      sumN B (fun b : ℕ =>
        step06_frob3 Lam (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V))
        = step06_frob3 Lam
            (step06_weightedOuter (step06_diagVec kc ka) V V)) :
    Spair + iota *
        step06_frob3 Lam
          (step06_subMat Q (step06_weightedOuter (step06_diagVec kc ka) V V)) +
      sumN B (fun b : ℕ =>
        Sga b - (1 / (B : ℝ)) * Spair -
          iota * step06_frob3 Lam
            (step06_subMat (step06_scaleMat (1 / (B : ℝ)) Q)
              (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V)))
      = sumN B Sga := by
  have hinner : ∀ b : ℕ,
      step06_frob3 Lam
        (step06_subMat (step06_scaleMat (1 / (B : ℝ)) Q)
          (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V))
      = (1 / (B : ℝ)) * step06_frob3 Lam Q -
        step06_frob3 Lam
          (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V) := by
    intro b
    rw [step06_frob3_subMat_scaleMat]
  have hA :
      sumN B (fun b : ℕ => Sga b - (1 / (B : ℝ)) * Spair)
        = sumN B Sga - Spair := by
    calc
      sumN B (fun b : ℕ => Sga b - (1 / (B : ℝ)) * Spair)
          = sumN B Sga -
              sumN B (fun _ : ℕ => (1 / (B : ℝ)) * Spair) := by
            rw [sumN_minus]
      _ = sumN B Sga - Spair := by
            rw [hConst Spair]
  have hBinner :
      sumN B (fun b : ℕ =>
        (1 / (B : ℝ)) * step06_frob3 Lam Q -
          step06_frob3 Lam
            (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V))
        = step06_frob3 Lam Q -
          step06_frob3 Lam
            (step06_weightedOuter (step06_diagVec kc ka) V V) := by
    calc
      sumN B (fun b : ℕ =>
        (1 / (B : ℝ)) * step06_frob3 Lam Q -
          step06_frob3 Lam
            (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V))
          = sumN B (fun _ : ℕ =>
                (1 / (B : ℝ)) * step06_frob3 Lam Q) -
            sumN B (fun b : ℕ =>
                step06_frob3 Lam
                  (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V)) := by
            rw [sumN_minus]
      _ = step06_frob3 Lam Q -
            step06_frob3 Lam
              (step06_weightedOuter (step06_diagVec kc ka) V V) := by
            rw [hConst (step06_frob3 Lam Q), hWeightedSum]
  have hOuter :
      sumN B (fun b : ℕ =>
        Sga b - (1 / (B : ℝ)) * Spair -
          iota * ((1 / (B : ℝ)) * step06_frob3 Lam Q -
            step06_frob3 Lam
              (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V)))
        = sumN B Sga - Spair -
          iota * (step06_frob3 Lam Q -
            step06_frob3 Lam
              (step06_weightedOuter (step06_diagVec kc ka) V V)) := by
    calc
      sumN B (fun b : ℕ =>
        Sga b - (1 / (B : ℝ)) * Spair -
          iota * ((1 / (B : ℝ)) * step06_frob3 Lam Q -
            step06_frob3 Lam
              (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V)))
          = sumN B (fun b : ℕ => Sga b - (1 / (B : ℝ)) * Spair) -
            sumN B (fun b : ℕ =>
              iota * ((1 / (B : ℝ)) * step06_frob3 Lam Q -
                step06_frob3 Lam
                  (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V))) := by
            rw [sumN_minus]
      _ = (sumN B Sga - Spair) -
            iota * sumN B (fun b : ℕ =>
              (1 / (B : ℝ)) * step06_frob3 Lam Q -
                step06_frob3 Lam
                  (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V)) := by
            rw [hA]
            rw [sumN_scale_l]
      _ = (sumN B Sga - Spair) -
            iota * (step06_frob3 Lam Q -
              step06_frob3 Lam
                (step06_weightedOuter (step06_diagVec kc ka) V V)) := by
            rw [hBinner]
  have hsumRewrite :
      sumN B (fun b : ℕ =>
        Sga b - (1 / (B : ℝ)) * Spair -
          iota * step06_frob3 Lam
            (step06_subMat (step06_scaleMat (1 / (B : ℝ)) Q)
              (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V)))
        = sumN B (fun b : ℕ =>
          Sga b - (1 / (B : ℝ)) * Spair -
            iota * ((1 / (B : ℝ)) * step06_frob3 Lam Q -
              step06_frob3 Lam
                (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V))) := by
    apply sumN_ext
    intro b hb
    rw [hinner b]
  have hAC :
      step06_frob3 Lam
        (step06_subMat Q (step06_weightedOuter (step06_diagVec kc ka) V V))
        = step06_frob3 Lam Q -
          step06_frob3 Lam
            (step06_weightedOuter (step06_diagVec kc ka) V V) := by
    rw [step06_frob3_subMat]
  calc
    Spair + iota *
        step06_frob3 Lam
          (step06_subMat Q (step06_weightedOuter (step06_diagVec kc ka) V V)) +
      sumN B (fun b : ℕ =>
        Sga b - (1 / (B : ℝ)) * Spair -
          iota * step06_frob3 Lam
            (step06_subMat (step06_scaleMat (1 / (B : ℝ)) Q)
              (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V)))
        = Spair + iota *
            (step06_frob3 Lam Q -
              step06_frob3 Lam
                (step06_weightedOuter (step06_diagVec kc ka) V V)) +
          sumN B (fun b : ℕ =>
            Sga b - (1 / (B : ℝ)) * Spair -
              iota * ((1 / (B : ℝ)) * step06_frob3 Lam Q -
                step06_frob3 Lam
                  (step06_weightedOuter (step06_diagVec kc ka) (Vb b) V))) := by
          rw [hAC, hsumRewrite]
    _ = Spair + iota *
            (step06_frob3 Lam Q -
              step06_frob3 Lam
                (step06_weightedOuter (step06_diagVec kc ka) V V)) +
          (sumN B Sga - Spair -
            iota * (step06_frob3 Lam Q -
              step06_frob3 Lam
                (step06_weightedOuter (step06_diagVec kc ka) V V))) := by
          rw [hOuter]
    _ = sumN B Sga := by
          ring

end V0035Cert
