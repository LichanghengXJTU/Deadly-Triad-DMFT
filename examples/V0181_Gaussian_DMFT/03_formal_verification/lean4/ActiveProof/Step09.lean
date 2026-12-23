import DMFTFoundations

noncomputable section

namespace V0181Cert

open DMFTFoundations

theorem v0181_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (N : ℕ) (sig_pi sig_mu : ℝ)
    (tau_vec xi_vec mD_vec mtau_vec a_vec b_vec s_vec : Vec)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0) :
    (∀ j, j < N →
      -(xi_vec j ^ 2) / 2 +
        2 * (-((tau_vec j + sig_mu * xi_vec j) ^ 2) / (2 * sig_pi ^ 2) +
          (xi_vec j ^ 2) / 2) =
      -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi_vec j + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau_vec j) ^ 2 +
        tau_vec j ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
    (∀ j, j < N →
      B2.BSN_E.E_val
          (fun w =>
            (mD_vec j + a_vec j * B2.BSN_Z1 w + b_vec j * B2.BSN_Z2 w) ^ 2 *
              (mtau_vec j + s_vec j * B2.BSN_Z1 w) ^ 2) =
        (mD_vec j ^ 2 + (a_vec j ^ 2 + b_vec j ^ 2)) *
            (mtau_vec j ^ 2 + s_vec j ^ 2) +
          4 * mD_vec j * mtau_vec j * (a_vec j * s_vec j) +
          2 * (a_vec j * s_vec j) ^ 2) ∧
    (sumN N
        (fun j =>
          B2.BSN_E.E_val
            (fun w =>
              (mD_vec j + a_vec j * B2.BSN_Z1 w + b_vec j * B2.BSN_Z2 w) ^ 2 *
                (mtau_vec j + s_vec j * B2.BSN_Z1 w) ^ 2)) =
      sumN N
        (fun j =>
          (mD_vec j ^ 2 + (a_vec j ^ 2 + b_vec j ^ 2)) *
              (mtau_vec j ^ 2 + s_vec j ^ 2) +
            4 * mD_vec j * mtau_vec j * (a_vec j * s_vec j) +
            2 * (a_vec j * s_vec j) ^ 2)) := by
  have hComp :
      ∀ j, j < N →
        -(xi_vec j ^ 2) / 2 +
          2 * (-((tau_vec j + sig_mu * xi_vec j) ^ 2) / (2 * sig_pi ^ 2) +
            (xi_vec j ^ 2) / 2) =
        -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi_vec j + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau_vec j) ^ 2 +
          tau_vec j ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2) := by
    intro j hj
    exact (eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu (tau_vec j) (xi_vec j) hspi hh).1
  have hWick :
      ∀ j, j < N →
        B2.BSN_E.E_val
            (fun w =>
              (mD_vec j + a_vec j * B2.BSN_Z1 w + b_vec j * B2.BSN_Z2 w) ^ 2 *
                (mtau_vec j + s_vec j * B2.BSN_Z1 w) ^ 2) =
          (mD_vec j ^ 2 + (a_vec j ^ 2 + b_vec j ^ 2)) *
              (mtau_vec j ^ 2 + s_vec j ^ 2) +
            4 * mD_vec j * mtau_vec j * (a_vec j * s_vec j) +
            2 * (a_vec j * s_vec j) ^ 2 := by
    intro j hj
    have hw := eq25_wick_2d_gaussian_moments_1_to_4 B2 (mD_vec j) (mtau_vec j) (s_vec j) (a_vec j) (b_vec j)
    exact hw.2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · exact hComp
  · exact hWick
  · apply sumN_ext
    intro j hj
    exact hWick j hj

end V0181Cert
