import DMFTFoundations

noncomputable section

namespace V0030Cert

open DMFTFoundations

theorem v0030_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (C_bound : ℝ) (wq rho_q : ℕ → ℝ)
    (sig_pi sig_mu tau xi : ℝ)
    (hsig_pos : 0 < sig_pi)
    (hsig_lt : sig_pi < sig_mu)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_bound : ∀ q, q < Q → rho_q q ≤ C_bound)
    (hC_repr : C_bound = rho_compact_R (4 / 5 : ℝ) 1 tau xi) :
    (-(((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2)) + xi ^ 2 / 2
       = -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
             (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
         + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    ∧ ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
       = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
         + (25 / 18 : ℝ) * tau ^ 2)
    ∧ sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  refine ⟨?_, ?_, ?_⟩
  · have hmu_pos : 0 < sig_mu := lt_trans hsig_pos hsig_lt
    have hpi_ne : sig_pi ≠ 0 := ne_of_gt hsig_pos
    have hpi2_ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi_ne
    have hdiff_pos : 0 < sig_mu - sig_pi := by linarith
    have hsum_pos : 0 < sig_mu + sig_pi := by linarith
    have hlam_pos : 0 < sig_mu ^ 2 - sig_pi ^ 2 := by
      have hm := mul_pos hdiff_pos hsum_pos
      nlinarith
    have hlam_ne : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hlam_pos
    field_simp [hpi2_ne, hlam_ne]
    ring
  · ring
  · have hsumN_nonneg : ∀ (n : ℕ) (f : ℕ → ℝ),
        (∀ q, q < n → 0 ≤ f q) → 0 ≤ sumN n f := by
      intro n
      induction n with
      | zero =>
          intro f _
          simp [sumN]
      | succ n ih =>
          intro f hf
          have hsn : sumN (n + 1) f = sumN n f + f n := by
            simp [sumN]
          rw [hsn]
          have h1 : 0 ≤ sumN n f :=
            ih f (fun q hq => hf q (Nat.lt_succ_of_lt hq))
          have h2 : 0 ≤ f n := hf n (Nat.lt_succ_self n)
          linarith
    let f : ℕ → ℝ := fun q => wq q * (C_bound - rho_q q)
    have hf_nonneg : ∀ q, q < Q → 0 ≤ f q := by
      intro q hq
      exact mul_nonneg (hw_nonneg q hq) (sub_nonneg.mpr (hrho_bound q hq))
    have hf_sum_nonneg : 0 ≤ sumN Q f := hsumN_nonneg Q f hf_nonneg
    have hf_eq : sumN Q f = C_bound - sumN Q (fun q => wq q * rho_q q) := by
      calc
        sumN Q f = sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := by
          exact sumN_ext Q f (fun q => wq q * C_bound - wq q * rho_q q)
            (fun q _ => by dsimp [f]; ring)
        _ = sumN Q (fun q => wq q * C_bound) - sumN Q (fun q => wq q * rho_q q) := by
          exact sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)
        _ = (sumN Q wq) * C_bound - sumN Q (fun q => wq q * rho_q q) := by
          rw [sumN_scale_r Q C_bound wq]
        _ = C_bound - sumN Q (fun q => wq q * rho_q q) := by
          rw [hsum]
          ring
    have hnonnegC : 0 ≤ C_bound - sumN Q (fun q => wq q * rho_q q) := by
      rw [← hf_eq]
      exact hf_sum_nonneg
    linarith

end V0030Cert

end
