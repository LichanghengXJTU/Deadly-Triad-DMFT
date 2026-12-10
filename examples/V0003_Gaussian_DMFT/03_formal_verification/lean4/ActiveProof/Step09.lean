import DMFTFoundations

noncomputable section

namespace V0003Cert

open DMFTFoundations

def step09QuadExp2 (f : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 12 : ℝ) * (
      (1 / 12 : ℝ) * f (-2) (-2)
    + (1 / 6 : ℝ) * f (-2) (-1)
    + (1 / 2 : ℝ) * f (-2) 0
    + (1 / 6 : ℝ) * f (-2) 1
    + (1 / 12 : ℝ) * f (-2) 2)
  + (1 / 6 : ℝ) * (
      (1 / 12 : ℝ) * f (-1) (-2)
    + (1 / 6 : ℝ) * f (-1) (-1)
    + (1 / 2 : ℝ) * f (-1) 0
    + (1 / 6 : ℝ) * f (-1) 1
    + (1 / 12 : ℝ) * f (-1) 2)
  + (1 / 2 : ℝ) * (
      (1 / 12 : ℝ) * f 0 (-2)
    + (1 / 6 : ℝ) * f 0 (-1)
    + (1 / 2 : ℝ) * f 0 0
    + (1 / 6 : ℝ) * f 0 1
    + (1 / 12 : ℝ) * f 0 2)
  + (1 / 6 : ℝ) * (
      (1 / 12 : ℝ) * f 1 (-2)
    + (1 / 6 : ℝ) * f 1 (-1)
    + (1 / 2 : ℝ) * f 1 0
    + (1 / 6 : ℝ) * f 1 1
    + (1 / 12 : ℝ) * f 1 2)
  + (1 / 12 : ℝ) * (
      (1 / 12 : ℝ) * f 2 (-2)
    + (1 / 6 : ℝ) * f 2 (-1)
    + (1 / 2 : ℝ) * f 2 0
    + (1 / 6 : ℝ) * f 2 1
    + (1 / 12 : ℝ) * f 2 2)

theorem v0003_step09_tilted_gaussian_and_wick_moments
    (sig_pi sig_mu tau xi h mD mtau a_d b_d s_t Cdd Cdt Ctt : ℝ)
    (hspi : sig_pi ≠ 0) (hh : h ≠ 0)
    (hh_eq : h = 2 * sig_mu ^ 2 - sig_pi ^ 2) :
    (-(xi ^ 2) / 2 +
        2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -(h / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (step09QuadExp2
        (fun z1 z2 => (mD + a_d * z1 + b_d * z2) ^ 2 *
          (mtau + s_t * z1) ^ 2)
      = (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
          4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2) ∧
    ((mD ^ 2 + Cdd) * (mtau ^ 2 + Ctt) + 4 * mD * mtau * Cdt +
        2 * Cdt ^ 2
      = mD ^ 2 * mtau ^ 2 + mD ^ 2 * Ctt + Cdd * mtau ^ 2 +
          Cdd * Ctt + 4 * mD * mtau * Cdt + 2 * Cdt ^ 2) := by
  constructor
  · rw [hh_eq] at hh ⊢
    have hspi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hspi
    have hden : 2 * sig_pi ^ 2 ≠ 0 := mul_ne_zero (by norm_num) hspi2
    field_simp [hspi2, hden, hh]
    ring
  · constructor
    · unfold step09QuadExp2
      dsimp only
      ring
    · ring

end V0003Cert
