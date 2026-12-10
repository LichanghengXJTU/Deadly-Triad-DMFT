import DMFTFoundations

noncomputable section

namespace V0016Cert

open DMFTFoundations

/-- The Isserlis/Wick fourth mixed moment pairing polynomial. -/
def wick4Gaussian (mD mtau Cdd Cdt Ctt : ℝ) : ℝ :=
  mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 + Cdd * Ctt
    + 4 * (mD * mtau * Cdt) + 2 * (Cdt * Cdt)

/-- Tilted variance of the first coordinate. -/
def CDDtilde (Cdd Cdt Ctt h : ℝ) : ℝ :=
  Cdd + 2 * Cdt ^ 2 / (h - 2 * Ctt)

/-- Tilted covariance between the coordinates. -/
def CDTtilde (Cdt Ctt h : ℝ) : ℝ :=
  h * Cdt / (h - 2 * Ctt)

/-- Tilted variance of the second coordinate. -/
def CTTtilde (Ctt h : ℝ) : ℝ :=
  h * Ctt / (h - 2 * Ctt)

/-- Tilted mean of the first coordinate. -/
def muDtilde (mD mtau Cdt Ctt h : ℝ) : ℝ :=
  mD + 2 * mtau * Cdt / (h - 2 * Ctt)

/-- Tilted mean of the second coordinate. -/
def muTtilde (mtau Ctt h : ℝ) : ℝ :=
  h * mtau / (h - 2 * Ctt)

theorem v0016_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi h Cdd Cdt Ctt mD mtau eta_mu : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : h = 2 * sig_mu ^ 2 - sig_pi ^ 2)
    (hhpos : 0 < h)
    (hCtt : 2 * Ctt < h)
    (heta : eta_mu = 0) :
    (h = 2 * sig_mu ^ 2 - sig_pi ^ 2) ∧
    (0 < h) ∧
    (0 < h / 2) ∧
    (Ctt < h / 2) ∧
    (0 < h - 2 * Ctt) ∧
    (eta_mu = 0) ∧
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (wick4Gaussian mD mtau Cdd Cdt Ctt
      = (mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2) ∧
    (wick4Gaussian (muDtilde mD mtau Cdt Ctt h) (muTtilde mtau Ctt h)
        (CDDtilde Cdd Cdt Ctt h) (CDTtilde Cdt Ctt h) (CTTtilde Ctt h)
      = ((muDtilde mD mtau Cdt Ctt h) ^ 2 + CDDtilde Cdd Cdt Ctt h)
          * ((muTtilde mtau Ctt h) ^ 2 + CTTtilde Ctt h)
        + 4 * (muDtilde mD mtau Cdt Ctt h) * (muTtilde mtau Ctt h) * (CDTtilde Cdt Ctt h)
        + 2 * (CDTtilde Cdt Ctt h) ^ 2) := by
  have hne_expr : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := by
    rw [← hh]
    exact ne_of_gt hhpos
  refine ⟨hh, hhpos, ?_, ?_, ?_, heta, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · have hp2 := (eq22_action_exponent_p2_completion_of_squares sig_pi sig_mu tau xi hspi hne_expr).1
    rw [hh]
    exact hp2
  · unfold wick4Gaussian
    ring
  · unfold wick4Gaussian
    ring

end V0016Cert
