import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step06_weighted_macro_split
    (N : ℕ)
    (P jw jp : ℕ → ℝ)
    (qww qwp qpp xw xp : ℝ) :
    sumN N (fun b => P b / 2 * (qww * (jw b - xw) ^ 2 + qpp * (jp b - xp) ^ 2))
      + sumN N (fun b => P b * ((jw b - xw) * qwp * (jp b - xp)))
      + sumN N (fun b => - (P b / 2) *
          ((qww * xw + qwp * xp) * xw + (qwp * xw + qpp * xp) * xp))
    =
    sumN N (fun b =>
      P b / 2 * (qww * (jw b) ^ 2 + 2 * qwp * (jw b) * (jp b) + qpp * (jp b) ^ 2)
      - P b * ((qww * xw + qwp * xp) * jw b + (qwp * xw + qpp * xp) * jp b)) := by
  have hper : ∀ b : ℕ,
      P b / 2 * (qww * (jw b - xw) ^ 2 + qpp * (jp b - xp) ^ 2)
        + P b * ((jw b - xw) * qwp * (jp b - xp))
        + (- (P b / 2) *
          ((qww * xw + qwp * xp) * xw + (qwp * xw + qpp * xp) * xp))
      =
      P b / 2 * (qww * (jw b) ^ 2 + 2 * qwp * (jw b) * (jp b) + qpp * (jp b) ^ 2)
        - P b * ((qww * xw + qwp * xp) * jw b + (qwp * xw + qpp * xp) * jp b) := by
    intro b
    ring
  rw [← sumN_plus N
      (fun b => P b / 2 * (qww * (jw b - xw) ^ 2 + qpp * (jp b - xp) ^ 2))
      (fun b => P b * ((jw b - xw) * qwp * (jp b - xp)))]
  rw [← sumN_plus N
      (fun b => P b / 2 * (qww * (jw b - xw) ^ 2 + qpp * (jp b - xp) ^ 2)
        + P b * ((jw b - xw) * qwp * (jp b - xp)))
      (fun b => - (P b / 2) *
          ((qww * xw + qwp * xp) * xw + (qwp * xw + qpp * xp) * xp))]
  apply sumN_ext
  intro b hb
  dsimp only
  exact hper b

end V0030Cert
