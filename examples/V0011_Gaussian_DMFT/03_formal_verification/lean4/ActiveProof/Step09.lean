import DMFTFoundations

noncomputable section

namespace V0011Cert

open DMFTFoundations

theorem v0011_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi Cdd Cdt Ctt mD mtau h : ℝ)
    (hspi : sig_pi ≠ 0)
    (hsmu : sig_mu ≠ 0)
    (hh : h = 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hne : h ≠ 0) :
    (-(xi ^ 2) / 2 +
        (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -(1 / 2 : ℝ) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) ∧
    (-(xi ^ 2) / 2 +
        2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (h - 2 * Ctt > 0 ↔ Ctt < h / 2) ∧
    ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
      = mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
        + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2) := by
  have hne' : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := by
    simpa [hh] using hne
  rw [hh]
  constructor
  · have hspi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hspi
    have hsmu2 : sig_mu ^ 2 ≠ 0 := pow_ne_zero 2 hsmu
    field_simp [hspi, hspi2, hsmu, hsmu2]
    ring
  · constructor
    · have hspi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hspi
      have hne2 : (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hne'
      field_simp [hspi, hspi2, hne', hne2]
      ring
    · constructor
      · constructor <;> intro hc <;> linarith
      · ring

end V0011Cert

end
