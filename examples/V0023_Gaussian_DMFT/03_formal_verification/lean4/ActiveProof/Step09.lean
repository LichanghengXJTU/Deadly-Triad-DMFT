import DMFTFoundations

noncomputable section

namespace V0023Cert

open DMFTFoundations

theorem v0023_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi h Cdd Cdt Ctt mD mtau : ℝ)
    (hspi : sig_pi ≠ 0)
    (hdef : h = 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hpos : 0 < h)
    (hdenpos : 0 < h - 2 * Ctt) :
    ( -(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h )
    ∧
    ( (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
        = mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
          + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2 )
    ∧
    (let CddT := Cdd + 2 * Cdt ^ 2 / (h - 2 * Ctt);
     let CdtT := h * Cdt / (h - 2 * Ctt);
     let CttT := h * Ctt / (h - 2 * Ctt);
     CddT * CttT - CdtT ^ 2 = h * (Cdd * Ctt - Cdt ^ 2) / (h - 2 * Ctt))
    ∧
    (0 < h / 2) := by
  constructor
  · have hhne : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := by
      intro hzero
      rw [← hdef] at hzero
      linarith
    rw [hdef]
    field_simp [hspi, hhne]
    ring
  · constructor
    · ring
    · constructor
      · have hden : h - 2 * Ctt ≠ 0 := by
          intro hzero
          linarith
        dsimp only
        field_simp [hden]
        ring
      · linarith

end V0023Cert
