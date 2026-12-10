import DMFTFoundations

noncomputable section

namespace V0017Cert

open DMFTFoundations

theorem v0017_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi h mD mtau a_d b_d s_t : ℝ)
    (hspi : sig_pi ≠ 0) (hh : h ≠ 0)
    (hdef : h = 2 * sig_mu ^ 2 - sig_pi ^ 2) :
    (-(xi ^ 2) / 2 +
        2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -(h / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    ((mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
          4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2
      = mD ^ 2 * mtau ^ 2 + mD ^ 2 * s_t ^ 2 +
          (a_d ^ 2 + b_d ^ 2) * mtau ^ 2 +
          (a_d ^ 2 + b_d ^ 2) * s_t ^ 2 +
          4 * mD * mtau * a_d * s_t + 2 * a_d ^ 2 * s_t ^ 2) := by
  constructor
  · subst h
    have hspi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hspi
    have hh0 : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := hh
    have hh2 : (2 * sig_mu ^ 2 - sig_pi ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hh0
    field_simp [hspi2, hh0, hh2]
    ring
  · ring

end V0017Cert
