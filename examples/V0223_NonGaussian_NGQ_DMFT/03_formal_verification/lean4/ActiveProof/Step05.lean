import DMFTFoundations

noncomputable section

namespace V0223Cert

open DMFTFoundations

theorem v0223_ngq_step05_trace_Q_parameters
    (B : ℕ) (eta_w eta_pi sig_pi2 : ℝ)
    (kc ka rho delta Ract : ℕ → ℝ)
    (K : Mat) :
    let cw : ℕ → ℝ := fun b => eta_w * kc b * rho b * delta b
    let cp : ℕ → ℝ := fun b => eta_pi * ka b * rho b * delta b * Ract b / sig_pi2
    let scale : ℝ := (1 : ℝ) / ((B : ℝ) ^ 2)
    let Qww : ℝ := scale * blin B B K cw cw
    let Qpp : ℝ := scale * blin B B K cp cp
    let Qwp : ℝ := scale * ((1 / 2) * (blin B B K cw cp + blin B B K cp cw))
    scale * blin B B K (fun b => cw b + cp b) (fun b => cw b + cp b) =
      Qww + Qpp + 2 * Qwp := by
  let cw : ℕ → ℝ := fun b => eta_w * kc b * rho b * delta b
  let cp : ℕ → ℝ := fun b => eta_pi * ka b * rho b * delta b * Ract b / sig_pi2
  let scale : ℝ := (1 : ℝ) / ((B : ℝ) ^ 2)
  change scale * blin B B K (fun b => cw b + cp b) (fun b => cw b + cp b) =
    scale * blin B B K cw cw +
    scale * blin B B K cp cp +
    2 * (scale * ((1 / 2) * (blin B B K cw cp + blin B B K cp cw)))
  unfold blin
  dsimp only
  have hInner : ∀ i : ℕ,
      sumN B (fun j => (cw i + cp i) * K i j * (cw j + cp j)) =
      sumN B (fun j => cw i * K i j * cw j) +
      sumN B (fun j => cp i * K i j * cp j) +
      sumN B (fun j => cw i * K i j * cp j) +
      sumN B (fun j => cp i * K i j * cw j) := by
    intro i
    have hPt :
        sumN B (fun j => (cw i + cp i) * K i j * (cw j + cp j)) =
        sumN B (fun j =>
          cw i * K i j * cw j +
            (cp i * K i j * cp j +
              (cw i * K i j * cp j + cp i * K i j * cw j))) := by
      apply sumN_ext B
      intro j _hj
      ring
    rw [hPt]
    rw [sumN_plus B]
    rw [sumN_plus B]
    rw [sumN_plus B]
    ring
  let Tww : ℝ := sumN B (fun i => sumN B (fun j => cw i * K i j * cw j))
  let Tpp : ℝ := sumN B (fun i => sumN B (fun j => cp i * K i j * cp j))
  let Twp : ℝ := sumN B (fun i => sumN B (fun j => cw i * K i j * cp j))
  let Tpw : ℝ := sumN B (fun i => sumN B (fun j => cp i * K i j * cw j))
  have hOuter :
      sumN B (fun i => sumN B (fun j => (cw i + cp i) * K i j * (cw j + cp j))) =
      Tww + Tpp + Twp + Tpw := by
    have hE :
        sumN B (fun i => sumN B (fun j => (cw i + cp i) * K i j * (cw j + cp j))) =
        sumN B (fun i =>
          sumN B (fun j => cw i * K i j * cw j) +
            (sumN B (fun j => cp i * K i j * cp j) +
              (sumN B (fun j => cw i * K i j * cp j) +
                sumN B (fun j => cp i * K i j * cw j)))) := by
      apply sumN_ext B
      intro i _hi
      rw [hInner i]
      ring
    rw [hE]
    rw [sumN_plus B]
    rw [sumN_plus B]
    rw [sumN_plus B]
    change Tww + (Tpp + (Twp + Tpw)) = Tww + Tpp + Twp + Tpw
    ring
  rw [hOuter]
  change scale * (Tww + Tpp + Twp + Tpw) =
    scale * Tww + scale * Tpp +
      2 * (scale * ((1 / 2) * (Twp + Tpw)))
  have hHalf : (2 : ℝ) * (1 / 2) = 1 := by norm_num
  have hTwo :
      2 * (scale * ((1 / 2) * (Twp + Tpw))) = scale * (Twp + Tpw) := by
    calc
      2 * (scale * ((1 / 2) * (Twp + Tpw)))
          = (2 * (1 / 2)) * (scale * (Twp + Tpw)) := by ring
      _ = 1 * (scale * (Twp + Tpw)) := by rw [hHalf]
      _ = scale * (Twp + Tpw) := by ring
  rw [hTwo]
  ring

end V0223Cert
