import DMFTFoundations

noncomputable section

namespace V0195Cert

open DMFTFoundations

theorem v0195_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi mD mtau s_t a_d b_d h : ℝ)
    (hspi : sig_pi ≠ 0) (hhdef : h = 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hh : h ≠ 0) : (h * sig_pi ^ 2 * xi ^ 2 - 2 * h * (tau + sig_mu * xi) ^ 2 = - (h ^ 2) * (xi + (2 * sig_mu / h) * tau) ^ 2 + 2 * sig_pi ^ 2 * tau ^ 2) ∧ (B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w) ^ 2) = (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) + 4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2) := by
  constructor
  · subst h
    have hden : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := hh
    field_simp [hden]
    ring
  · have hwick :=
        (eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d).2.2.2.2.2
    dsimp only at hwick
    exact hwick

end V0195Cert
