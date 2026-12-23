import DMFTFoundations

noncomputable section

namespace V0183Cert

open DMFTFoundations

theorem v0183_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ) :
    (let h := 2 * sig_mu ^ 2 - sig_pi ^ 2;
      -(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (let E := B2.BSN_E;
     let Z1 := B2.BSN_Z1;
     let Z2 := B2.BSN_Z2;
     let tau := fun w => mtau + s_t * Z1 w;
     let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w;
     let v_tau := s_t ^ 2;
     let c_Dt := a_d * s_t;
     let v_D := a_d ^ 2 + b_d ^ 2;
     (E.E_val Delta = mD) ∧
     (E.E_val tau = mtau) ∧
     (E.E_val (fun w => Delta w * tau w) = mD * mtau + c_Dt) ∧
     (E.E_val (fun w => Delta w ^ 2) = mD ^ 2 + v_D) ∧
     (E.E_val (fun w => Delta w ^ 2 * tau w) = (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt) ∧
     (E.E_val (fun w => Delta w ^ 2 * tau w ^ 2) =
       (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2)) := by
  constructor
  · exact (eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hh).1
  · exact eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau s_t a_d b_d

end V0183Cert

end
