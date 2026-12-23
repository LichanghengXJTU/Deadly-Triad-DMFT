import DMFTFoundations

noncomputable section

namespace V0190Cert

open DMFTFoundations

theorem v0190_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (sig_pi sig_mu tau xi B_tau C_bound : ℝ)
    (wq tau_q xi_q : ℕ → ℝ) (rho_q : ℕ → ℝ)
    (hpi : sig_pi ≠ 0)
    (hdiff : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    (hweight : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_def : ∀ q, q < Q →
      rho_q q = rho_compact_R sig_pi sig_mu (tau_q q) (xi_q q))
    (hrho_le : ∀ q, q < Q → rho_q q ≤ C_bound) :
    (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2
      =
      -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
        + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) ∧
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      =
      -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2) ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  have h_sum_nonneg :
      ∀ (n : ℕ) (f : ℕ → ℝ),
        (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
    intro n
    induction n with
    | zero =>
        intro f hf
        simp [sumN]
    | succ n ih =>
        intro f hf
        have h1 : 0 ≤ sumN n f :=
          ih f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
        have h2 : 0 ≤ f n := hf n (Nat.lt_succ_self n)
        have hrec : sumN (Nat.succ n) f = sumN n f + f n := by
          simp [sumN]
        rw [hrec]
        exact add_nonneg h1 h2
  refine ⟨?_, ?_, ?_⟩
  · have hpi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hpi
    field_simp [hpi2, hdiff]
    ring
  · ring
  · have hf_nonneg :
        ∀ i, i < Q → 0 ≤ wq i * C_bound - wq i * rho_q i := by
      intro i hi
      have hw : 0 ≤ wq i := hw_nonneg i hi
      have hr : rho_q i ≤ C_bound := hrho_le i hi
      have hsub : 0 ≤ C_bound - rho_q i := sub_nonneg.mpr hr
      have hprod : 0 ≤ wq i * (C_bound - rho_q i) := mul_nonneg hw hsub
      have hrew : wq i * C_bound - wq i * rho_q i
          = wq i * (C_bound - rho_q i) := by
        ring
      rw [hrew]
      exact hprod
    have hsum_nonneg :
        0 ≤ sumN Q (fun i => wq i * C_bound - wq i * rho_q i) :=
      h_sum_nonneg Q (fun i => wq i * C_bound - wq i * rho_q i) hf_nonneg
    have hsum_eq :
        sumN Q (fun i => wq i * C_bound - wq i * rho_q i)
          = C_bound - sumN Q (fun i => wq i * rho_q i) := by
      rw [sumN_minus]
      have hscale : sumN Q (fun i => wq i * C_bound) = C_bound := by
        rw [sumN_scale_r, hweight]
        ring
      rw [hscale]
    rw [hsum_eq] at hsum_nonneg
    linarith

end V0190Cert
