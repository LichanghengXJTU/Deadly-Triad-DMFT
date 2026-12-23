import DMFTFoundations

noncomputable section

namespace V0232Cert

open DMFTFoundations

theorem v0232_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ)
    (sig_pi sig_mu tau xi C_bound : ℝ)
    (wq rho_q : ℕ → ℝ)
    (hsig_pi : 0 < sig_pi)
    (hsig_lt : sig_pi < sig_mu)
    (hweights_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_q_le : ∀ q, q < Q → rho_q q ≤ rho_compact_R sig_pi sig_mu tau xi)
    (hrho_bound : rho_compact_R sig_pi sig_mu tau xi ≤ C_bound) :
    (xi ^ 2 / 2 - (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) =
      -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
        (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
        tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2 =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 +
        (25 / 18 : ℝ) * tau ^ 2)
    ∧
    (sumN Q (fun q => wq q * rho_q q) ≤ C_bound) := by
  constructor
  · have hdiff_factor : sig_mu ^ 2 - sig_pi ^ 2 = (sig_mu - sig_pi) * (sig_mu + sig_pi) := by
      ring
    have hdiff_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2 := by
      rw [hdiff_factor]
      exact mul_pos (sub_pos.mpr hsig_lt) (by linarith)
    have hdiff_ne : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hdiff_pos
    have hspi2_ne : sig_pi ^ 2 ≠ 0 := ne_of_gt (pow_pos hsig_pi 2)
    field_simp [hspi2_ne, hdiff_ne]
    ring
  · constructor
    · ring
    · have hpoint : ∀ q, q < Q → wq q * rho_q q ≤ wq q * C_bound := by
        intro q hq
        exact mul_le_mul_of_nonneg_left
          (le_trans (hrho_q_le q hq) hrho_bound)
          (hw_nonneg q hq)
      have step09_sumN_mono : ∀ (n : ℕ) (f g : ℕ → ℝ),
          (∀ q, q < n → f q ≤ g q) → sumN n f ≤ sumN n g := by
        intro n f g hle
        induction n with
        | zero =>
            simp [sumN]
        | succ m ih =>
            have hlt : m < Nat.succ m := Nat.lt_succ_self m
            have hrest : ∀ q, q < m → f q ≤ g q := by
              intro q hq
              exact hle q (Nat.lt_trans hq hlt)
            have hm : f m ≤ g m := hle m hlt
            change sumN m f + f m ≤ sumN m g + g m
            linarith [ih hrest, hm]
      have hmono :
          sumN Q (fun q => wq q * rho_q q) ≤
            sumN Q (fun q => wq q * C_bound) :=
        step09_sumN_mono Q (fun q => wq q * rho_q q) (fun q => wq q * C_bound) hpoint
      calc
        sumN Q (fun q => wq q * rho_q q)
            ≤ sumN Q (fun q => wq q * C_bound) := hmono
        _ = sumN Q wq * C_bound := sumN_scale_r Q C_bound wq
        _ = 1 * C_bound := by rw [hweights_sum]
        _ = C_bound := by ring

end V0232Cert
