import DMFTFoundations

noncomputable section

namespace V0005Cert

open DMFTFoundations

theorem v0005_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi h : ℝ)
    (hspi : sig_pi ≠ 0)
    (hhpos : 0 < h)
    (hhdef : h = 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (mD mtau Cdd Cdt Ctt vD vT : ℝ)
    (hCdd : Cdd = vD ^ 2 + vT ^ 2)
    (hCtt : Ctt = vT ^ 2)
    (hCdt : Cdt = vD * vT) :
    0 < 2 * sig_mu ^ 2 - sig_pi ^ 2 ∧
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
              (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
    B2.BSN_E.E_val
        (fun w => (mD + vD * B2.BSN_Z1 w + vT * B2.BSN_Z2 w) ^ 2 *
          (mtau + vT * B2.BSN_Z1 w) ^ 2)
      = (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) +
          4 * mD * mtau * Cdt + 2 * Cdt ^ 2 := by
  have hpos : 0 < 2 * sig_mu ^ 2 - sig_pi ^ 2 := by
    rw [← hhdef]
    exact hhpos
  have hhne : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hpos
  have h22 := eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hhne
  dsimp only at h22
  have h25 := eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau vT vD vT
  repeat' (rcases h25 with ⟨_, h25⟩)
  refine ⟨hpos, ?_, ?_⟩
  · simpa using h22.1
  · rw [hCdd, hCtt, hCdt]
    exact h25

end V0005Cert
