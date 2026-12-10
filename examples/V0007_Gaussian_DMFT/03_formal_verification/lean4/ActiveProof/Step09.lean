import DMFTFoundations

noncomputable section

namespace V0007Cert

open DMFTFoundations

class ConjExtract (P : Prop) (Q : Prop) where
  extract : P → Q

instance conjExtractSelf (Q : Prop) : ConjExtract Q Q where
  extract := fun h => h

instance conjExtractTail (A P Q : Prop) [inst : ConjExtract P Q] : ConjExtract (A ∧ P) Q where
  extract := fun h => inst.extract h.2

theorem v0007_step09_tilted_gaussian_and_wick_moments
    {Omega : Type*} (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi h Cdd Cdt Ctt mD mtau : ℝ)
    (hspi : sig_pi ≠ 0)
    (hdef : h = 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hpos : 0 < h) :
    (-(xi ^ 2) / 2 +
        2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h)
    ∧
    B2.BSN_E.E_val
      (fun w => (mD + Cdd * B2.BSN_Z1 w + Cdt * B2.BSN_Z2 w) ^ 2 *
        (mtau + Ctt * B2.BSN_Z1 w) ^ 2)
      = (mD ^ 2 + (Cdd ^ 2 + Cdt ^ 2)) * (mtau ^ 2 + Ctt ^ 2) +
          4 * mD * mtau * (Cdd * Ctt) + 2 * (Cdd * Ctt) ^ 2 := by
  constructor
  · have hnonzero : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := by
      rw [← hdef]
      exact ne_of_gt hpos
    have hp2 := (eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hnonzero).1
    simpa [hdef] using hp2
  · exact ConjExtract.extract (eq25_wick_2d_gaussian_moments_1_to_4 B2 mD mtau Ctt Cdd Cdt)

end V0007Cert
