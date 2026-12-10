import DMFTFoundations

noncomputable section
namespace V0021Cert
open DMFTFoundations

theorem v0021_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi Cdd Cdt Ctt mD mtau : ℝ)
    (hspi : sig_pi ≠ 0)
    (hgap : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0) :
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
      ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2 =
        mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt +
          4 * mD * mtau * Cdt + 2 * Cdt ^ 2) := by
  have h22 := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hgap
  dsimp only at h22 ⊢
  exact ⟨h22.1, by ring⟩

end V0021Cert
