import DMFTFoundations

noncomputable section

namespace V0166Cert

open DMFTFoundations

theorem v0166_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka gw gp : Vec) (K : Mat) :
    let invB2 : ℝ := (1 : ℝ) / ((B : ℝ) * (B : ℝ))
    let qww : ℝ :=
      invB2 * blin B B K (fun b => kc b * gw b) (fun c => kc c * gw c)
    let qpp : ℝ :=
      invB2 * blin B B K (fun b => ka b * gp b) (fun c => ka c * gp c)
    let qwp : ℝ :=
      invB2 * blin B B K (fun b => kc b * gw b) (fun c => ka c * gp c)
    qww + qpp + qwp =
      invB2 * (
        sumN B (fun b =>
          (kc b * kc b * gw b * gw b +
            ka b * ka b * gp b * gp b +
            kc b * ka b * gw b * gp b) * K b b)
        + sumN B (fun b =>
          sumN B (fun c =>
            (kc b * kc c * gw b * gw c +
              ka b * ka c * gp b * gp c +
              kc b * ka c * gw b * gp c) * K b c)
          - (kc b * kc b * gw b * gw b +
              ka b * ka b * gp b * gp b +
              kc b * ka b * gw b * gp b) * K b b)) := by
  let d : ℝ := (1 : ℝ) / ((B : ℝ) * (B : ℝ))
  let SW : ℕ → ℝ := fun b =>
    sumN B (fun c => (kc b * gw b) * K b c * (kc c * gw c))
  let SP : ℕ → ℝ := fun b =>
    sumN B (fun c => (ka b * gp b) * K b c * (ka c * gp c))
  let SX : ℕ → ℝ := fun b =>
    sumN B (fun c => (kc b * gw b) * K b c * (ka c * gp c))
  let SC : ℕ → ℝ := fun b =>
    sumN B (fun c =>
      (kc b * kc c * gw b * gw c +
        ka b * ka c * gp b * gp c +
        kc b * ka c * gw b * gp c) * K b c)
  let SD : ℕ → ℝ := fun b =>
    (kc b * kc b * gw b * gw b +
      ka b * ka b * gp b * gp b +
      kc b * ka b * gw b * gp b) * K b b
  let SO : ℕ → ℝ := fun b =>
    sumN B (fun c =>
      (kc b * kc c * gw b * gw c +
        ka b * ka c * gp b * gp c +
        kc b * ka c * gw b * gp c) * K b c) -
    (kc b * kc b * gw b * gw b +
      ka b * ka b * gp b * gp b +
      kc b * ka b * gw b * gp b) * K b b
  change d * sumN B SW + d * sumN B SP + d * sumN B SX =
    d * (sumN B SD + sumN B SO)
  have hInner : ∀ b : ℕ, SW b + SP b + SX b = SC b := by
    intro b
    have h12 :
        sumN B (fun c => (kc b * gw b) * K b c * (kc c * gw c)) +
        sumN B (fun c => (ka b * gp b) * K b c * (ka c * gp c)) =
        sumN B (fun c =>
          (kc b * gw b) * K b c * (kc c * gw c) +
          (ka b * gp b) * K b c * (ka c * gp c)) :=
      (sumN_plus B
        (fun c => (kc b * gw b) * K b c * (kc c * gw c))
        (fun c => (ka b * gp b) * K b c * (ka c * gp c))).symm
    have h123 :
        sumN B (fun c =>
          (kc b * gw b) * K b c * (kc c * gw c) +
          (ka b * gp b) * K b c * (ka c * gp c)) +
        sumN B (fun c => (kc b * gw b) * K b c * (ka c * gp c)) =
        sumN B (fun c =>
          ((kc b * gw b) * K b c * (kc c * gw c) +
            (ka b * gp b) * K b c * (ka c * gp c)) +
          (kc b * gw b) * K b c * (ka c * gp c)) :=
      (sumN_plus B
        (fun c =>
          (kc b * gw b) * K b c * (kc c * gw c) +
          (ka b * gp b) * K b c * (ka c * gp c))
        (fun c => (kc b * gw b) * K b c * (ka c * gp c))).symm
    have hRing :
        sumN B (fun c =>
          ((kc b * gw b) * K b c * (kc c * gw c) +
            (ka b * gp b) * K b c * (ka c * gp c)) +
          (kc b * gw b) * K b c * (ka c * gp c)) =
        sumN B (fun c =>
          (kc b * kc c * gw b * gw c +
            ka b * ka c * gp b * gp c +
            kc b * ka c * gw b * gp c) * K b c) := by
      apply sumN_ext
      intro c hc
      ring
    change
      sumN B (fun c => (kc b * gw b) * K b c * (kc c * gw c)) +
      sumN B (fun c => (ka b * gp b) * K b c * (ka c * gp c)) +
      sumN B (fun c => (kc b * gw b) * K b c * (ka c * gp c)) =
      sumN B (fun c =>
        (kc b * kc c * gw b * gw c +
          ka b * ka c * gp b * gp c +
          kc b * ka c * gw b * gp c) * K b c)
    exact (congrArg
      (fun z : ℝ =>
        z + sumN B (fun c => (kc b * gw b) * K b c * (ka c * gp c)))
      h12).trans (h123.trans hRing)
  have hOut12 :
      sumN B SW + sumN B SP = sumN B (fun b => SW b + SP b) :=
    (sumN_plus B SW SP).symm
  have hOut123 :
      sumN B (fun b => SW b + SP b) + sumN B SX =
      sumN B (fun b => (SW b + SP b) + SX b) :=
    (sumN_plus B (fun b => SW b + SP b) SX).symm
  have hOutFinal :
      sumN B (fun b => (SW b + SP b) + SX b) = sumN B SC := by
    apply sumN_ext
    intro b hb
    exact hInner b
  have hSum :
      sumN B SW + sumN B SP + sumN B SX = sumN B SC :=
    (congrArg (fun z : ℝ => z + sumN B SX) hOut12).trans
      (hOut123.trans hOutFinal)
  have hDiagPoint : ∀ b : ℕ, SD b + SO b = SC b := by
    intro b
    change
      ((kc b * kc b * gw b * gw b +
          ka b * ka b * gp b * gp b +
          kc b * ka b * gw b * gp b) * K b b) +
      (sumN B (fun c =>
          (kc b * kc c * gw b * gw c +
            ka b * ka c * gp b * gp c +
            kc b * ka c * gw b * gp c) * K b c) -
        (kc b * kc b * gw b * gw b +
          ka b * ka b * gp b * gp b +
          kc b * ka b * gw b * gp b) * K b b) =
      sumN B (fun c =>
        (kc b * kc c * gw b * gw c +
          ka b * ka c * gp b * gp c +
          kc b * ka c * gw b * gp c) * K b c)
    ring
  have hDiagAdd :
      sumN B SD + sumN B SO = sumN B (fun b => SD b + SO b) :=
    (sumN_plus B SD SO).symm
  have hDiagExt :
      sumN B (fun b => SD b + SO b) = sumN B SC := by
    apply sumN_ext
    intro b hb
    exact hDiagPoint b
  have hDiag :
      sumN B SD + sumN B SO = sumN B SC :=
    hDiagAdd.trans hDiagExt
  have hFactor :
      d * sumN B SW + d * sumN B SP + d * sumN B SX =
      d * (sumN B SW + sumN B SP + sumN B SX) := by
    ring
  exact hFactor.trans
    ((congrArg (fun z : ℝ => d * z) hSum).trans
      (congrArg (fun z : ℝ => d * z) hDiag.symm))

end V0166Cert

end
