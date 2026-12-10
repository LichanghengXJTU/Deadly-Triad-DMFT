import DMFTFoundations

noncomputable section

namespace V0012Cert

open DMFTFoundations

theorem v0012_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi Cdd Cdt Ctt mD mtau h : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : h = 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hhne : h ≠ 0) :
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h)
    ∧
    (((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2)
        = (mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
            + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2)) := by
  constructor
  · have hspi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hspi
    have htwo_spi : 2 * sig_pi ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hspi2
    have hhne' : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := by
      simpa [← hh] using hhne
    rw [hh]
    field_simp [hspi2, htwo_spi, hhne']
    ring
  · ring

end V0012Cert
