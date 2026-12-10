import DMFTFoundations

noncomputable section

namespace V0015Cert

open DMFTFoundations

theorem v0015_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi h mD mtau Cdd Cdt Ctt : ℝ)
    (hspi : sig_pi ≠ 0)
    (hmu : sig_mu ≠ 0)
    (hh : h = 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hhne : h ≠ 0) :
    (-(xi ^ 2) / 2 + (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -(1 / 2 : ℝ) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) ∧
    ((-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
      ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
        = mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
          + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2)) := by
  have h1 :
      (-(xi ^ 2) / 2 + (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(1 / 2 : ℝ) * ((sig_mu / sig_pi) * (xi + tau / sig_mu)) ^ 2) := by
    have hspi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hspi
    have hmu2 : sig_mu ^ 2 ≠ 0 := pow_ne_zero 2 hmu
    field_simp [hspi, hmu, hspi2, hmu2]
    ring
  have h2 :
      (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) := by
    have hz : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := by
      simpa [hh] using hhne
    have hp2 :=
      (eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hz).1
    simpa [hh] using hp2
  have h3 :
      ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2
        = mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
          + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2) := by
    ring
  exact And.intro h1 (And.intro h2 h3)

end V0015Cert
