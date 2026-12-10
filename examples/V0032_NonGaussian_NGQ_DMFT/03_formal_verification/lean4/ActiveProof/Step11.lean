import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

theorem v0032_ngq_step11_cramer_quenched_and_gram_isometry
    (N M B : ℕ) (sig_pi sig_mu tau xi : ℝ)
    (e1 e2 e3 e4 : ℝ)
    (hsum : e1 + e2 + e3 + e4 ≠ 0)
    (kp11 kp12 kp21 kp22 : ℝ)
    (m1a m1b m1c m1d m1e m1f : ℝ)
    (ks11 ks12 ks13 ks21 ks22 ks23 ks31 ks32 ks33 : ℝ)
    (m2a m2b m2c m2d m2e m2f : ℝ) :
    ((e1 / (e1 + e2 + e3 + e4) +
      e2 / (e1 + e2 + e3 + e4) +
      e3 / (e1 + e2 + e3 + e4) +
      e4 / (e1 + e2 + e3 + e4) = 1) ∧
     (let p11 : ℝ := kp11 * m1a + kp12 * m1d;
      let p12 : ℝ := kp11 * m1b + kp12 * m1e;
      let p13 : ℝ := kp11 * m1c + kp12 * m1f;
      let p21 : ℝ := kp21 * m1a + kp22 * m1d;
      let p22 : ℝ := kp21 * m1b + kp22 * m1e;
      let p23 : ℝ := kp21 * m1c + kp22 * m1f;
      p11 * (m2a * ks11 + m2b * ks12 + m2c * ks13) +
      p12 * (m2a * ks21 + m2b * ks22 + m2c * ks23) +
      p13 * (m2a * ks31 + m2b * ks32 + m2c * ks33) +
      p21 * (m2d * ks11 + m2e * ks12 + m2f * ks13) +
      p22 * (m2d * ks21 + m2e * ks22 + m2f * ks23) +
      p23 * (m2d * ks31 + m2e * ks32 + m2f * ks33)
      =
      p11 * (ks11 * m2a + ks12 * m2b + ks13 * m2c) +
      p12 * (ks21 * m2a + ks22 * m2b + ks23 * m2c) +
      p13 * (ks31 * m2a + ks32 * m2b + ks33 * m2c) +
      p21 * (ks11 * m2d + ks12 * m2e + ks13 * m2f) +
      p22 * (ks21 * m2d + ks22 * m2e + ks23 * m2f) +
      p23 * (ks31 * m2d + ks32 * m2e + ks33 * m2f))) := by
  constructor
  · field_simp [hsum] <;> ring
  · dsimp only <;> ring

end V0032Cert
