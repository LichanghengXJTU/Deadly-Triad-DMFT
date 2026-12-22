import DMFTFoundations
noncomputable section
namespace V0060Cert
open DMFTFoundations

theorem v0060_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q tau_q xi_q : ℕ → ℝ)
    (sig_pi sig_mu xi tau C_bound : ℝ)
    (hw_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_repr : ∀ q, q < Q →
      rho_q q = rho_compact_R sig_pi sig_mu (tau_q q) (xi_q q))
    (hrho_bound : ∀ q, q < Q → rho_q q ≤ C_bound)
    (hSigPiPos : 0 < sig_pi)
    (hSigMuPos : 0 < sig_mu)
    (hDeltaPos : 0 < sig_mu ^ 2 - sig_pi ^ 2) :
    ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2
        = (-(9 / 32)) * (xi + (25 / 9) * tau) ^ 2
          + (25 / 18) * tau ^ 2)
    ∧ (sumN Q (fun q => wq q * rho_q q) ≤ C_bound)
    ∧ ((- (tau + sig_mu * xi) ^ 2 / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) := by
  have hsum_nonneg : ∀ n (f : ℕ → ℝ),
      (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
    intro n
    induction n with
    | zero =>
        intro f hf
        have h0 : sumN 0 f = 0 := by simp [sumN]
        rw [h0]
    | succ n ih =>
        intro f hf
        have ih' : 0 ≤ sumN n f :=
          ih f (fun i hi => hf i (Nat.lt_succ_of_lt hi))
        have hn : 0 ≤ f n := hf n (Nat.lt_succ_self n)
        have hsucc : sumN (n + 1) f = sumN n f + f n := by
          simp [sumN]
        rw [hsucc]
        exact add_nonneg ih' hn
  have hsum_le : ∀ n (f g : ℕ → ℝ),
      (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
    intro n f g hfg
    have hnonneg : ∀ i, i < n → 0 ≤ g i - f i := by
      intro i hi
      linarith [hfg i hi]
    have h0 := hsum_nonneg n (fun i => g i - f i) hnonneg
    have hminus := sumN_minus n g f
    rw [hminus] at h0
    linarith
  refine ⟨?_, ?_, ?_⟩
  · ring
  · have hprod : ∀ q, q < Q → wq q * rho_q q ≤ wq q * C_bound := by
      intro q hq
      exact mul_le_mul_of_nonneg_left (hrho_bound q hq) (hw_nonneg q hq)
    have hbound :=
      hsum_le Q (fun q => wq q * rho_q q) (fun q => wq q * C_bound) hprod
    have hconst : sumN Q (fun q => wq q * C_bound) = C_bound := by
      calc
        sumN Q (fun q => wq q * C_bound)
            = sumN Q wq * C_bound := sumN_scale_r Q C_bound wq
        _ = 1 * C_bound := by rw [hw_sum]
        _ = C_bound := by ring
    linarith
  · have hSigPi : sig_pi ≠ 0 := ne_of_gt hSigPiPos
    have hDelta : sig_mu ^ 2 - sig_pi ^ 2 ≠ 0 := ne_of_gt hDeltaPos
    have hpi2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hSigPi
    field_simp [hpi2, hDelta]
    ring

end V0060Cert
