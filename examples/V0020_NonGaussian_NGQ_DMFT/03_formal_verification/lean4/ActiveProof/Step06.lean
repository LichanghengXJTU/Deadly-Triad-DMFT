import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

theorem v0020_ngq_step06_weighted_macro_split
    (B : ℕ) (O Lam P : ℕ → ℝ) (Obar : ℝ)
    (hOne : sumN B (fun _ => (1 : ℝ)) = (B : ℝ))
    (hObar : (B : ℝ) * Obar = sumN B O) :
    (B : ℝ) / 2 * Obar ^ 2
      + sumN B (fun b => Lam b * (Obar - O b))
      + sumN B (fun b =>
          (1 / 2 : ℝ) * (O b - Obar) ^ 2
            + Lam b * (O b - Obar)
            - Real.log (P b))
      =
    sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b)) := by
  have hObar' : sumN B O = (B : ℝ) * Obar := hObar.symm
  have hCombine :
      sumN B (fun b => Lam b * (Obar - O b))
        + sumN B (fun b =>
            (1 / 2 : ℝ) * (O b - Obar) ^ 2
              + Lam b * (O b - Obar)
              - Real.log (P b))
      = sumN B (fun b =>
          Lam b * (Obar - O b)
            + ((1 / 2 : ℝ) * (O b - Obar) ^ 2
                + Lam b * (O b - Obar)
                - Real.log (P b))) := by
    exact (sumN_plus B
      (fun b => Lam b * (Obar - O b))
      (fun b => (1 / 2 : ℝ) * (O b - Obar) ^ 2
                  + Lam b * (O b - Obar)
                  - Real.log (P b))).symm
  have hPoint :
      sumN B (fun b =>
          Lam b * (Obar - O b)
            + ((1 / 2 : ℝ) * (O b - Obar) ^ 2
                + Lam b * (O b - Obar)
                - Real.log (P b)))
      = sumN B (fun b =>
          ((1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b) - Obar * O b)
            + (1 / 2 : ℝ) * Obar ^ 2) := by
    apply sumN_ext
    intro b _
    ring
  have hSplit :
      sumN B (fun b =>
          ((1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b) - Obar * O b)
            + (1 / 2 : ℝ) * Obar ^ 2)
      = sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b))
        - Obar * sumN B O
        + sumN B (fun _ => (1 / 2 : ℝ) * Obar ^ 2) := by
    have h1 :
        sumN B (fun b =>
            ((1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b) - Obar * O b)
              + (1 / 2 : ℝ) * Obar ^ 2)
        = sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b) - Obar * O b)
          + sumN B (fun _ => (1 / 2 : ℝ) * Obar ^ 2) :=
      sumN_plus B
        (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b) - Obar * O b)
        (fun _ => (1 / 2 : ℝ) * Obar ^ 2)
    have h2 :
        sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b) - Obar * O b)
        = sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b))
          - sumN B (fun b => Obar * O b) :=
      sumN_minus B
        (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b))
        (fun b => Obar * O b)
    have h3 :
        sumN B (fun b => Obar * O b) = Obar * sumN B O :=
      sumN_scale_l B Obar O
    calc
      sumN B (fun b =>
          ((1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b) - Obar * O b)
            + (1 / 2 : ℝ) * Obar ^ 2)
          = sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b) - Obar * O b)
            + sumN B (fun _ => (1 / 2 : ℝ) * Obar ^ 2) := h1
      _ = (sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b))
              - sumN B (fun b => Obar * O b))
            + sumN B (fun _ => (1 / 2 : ℝ) * Obar ^ 2) := by rw [h2]
      _ = (sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b))
              - Obar * sumN B O)
            + sumN B (fun _ => (1 / 2 : ℝ) * Obar ^ 2) := by rw [h3]
  have hConst :
      sumN B (fun _ => (1 / 2 : ℝ) * Obar ^ 2)
        = (B : ℝ) / 2 * Obar ^ 2 := by
    calc
      sumN B (fun _ => (1 / 2 : ℝ) * Obar ^ 2)
          = sumN B (fun _ => ((1 / 2 : ℝ) * Obar ^ 2) * (1 : ℝ)) := by
            apply sumN_ext
            intro b _
            ring
      _ = ((1 / 2 : ℝ) * Obar ^ 2) * sumN B (fun _ => (1 : ℝ)) :=
            sumN_scale_l B ((1 / 2 : ℝ) * Obar ^ 2) (fun _ => (1 : ℝ))
      _ = ((1 / 2 : ℝ) * Obar ^ 2) * (B : ℝ) := by
            rw [hOne]
      _ = (B : ℝ) / 2 * Obar ^ 2 := by
            ring
  calc
    (B : ℝ) / 2 * Obar ^ 2
        + sumN B (fun b => Lam b * (Obar - O b))
        + sumN B (fun b =>
            (1 / 2 : ℝ) * (O b - Obar) ^ 2
              + Lam b * (O b - Obar)
              - Real.log (P b))
        = (B : ℝ) / 2 * Obar ^ 2
            + (sumN B (fun b => Lam b * (Obar - O b))
                + sumN B (fun b =>
                    (1 / 2 : ℝ) * (O b - Obar) ^ 2
                      + Lam b * (O b - Obar)
                      - Real.log (P b))) := by
          ring
    _ = (B : ℝ) / 2 * Obar ^ 2
          + sumN B (fun b =>
              Lam b * (Obar - O b)
                + ((1 / 2 : ℝ) * (O b - Obar) ^ 2
                    + Lam b * (O b - Obar)
                    - Real.log (P b))) := by
          rw [hCombine]
    _ = (B : ℝ) / 2 * Obar ^ 2
          + sumN B (fun b =>
              ((1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b) - Obar * O b)
                + (1 / 2 : ℝ) * Obar ^ 2) := by
          rw [hPoint]
    _ = (B : ℝ) / 2 * Obar ^ 2
          + (sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b))
              - Obar * sumN B O
              + sumN B (fun _ => (1 / 2 : ℝ) * Obar ^ 2)) := by
          rw [hSplit]
    _ = (B : ℝ) / 2 * Obar ^ 2
          + (sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b))
              - Obar * ((B : ℝ) * Obar)
              + (B : ℝ) / 2 * Obar ^ 2) := by
          rw [hConst, hObar']
    _ = sumN B (fun b => (1 / 2 : ℝ) * (O b) ^ 2 - Real.log (P b)) := by
          ring

end V0020Cert
