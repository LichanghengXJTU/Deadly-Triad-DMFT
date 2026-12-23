import DMFTFoundations

noncomputable section

namespace V0168Cert

open DMFTFoundations

lemma step09_sumN_nonneg (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumN n f := by
  induction n with
  | zero =>
      have h0 : sumN 0 f = 0 := by
        calc
          sumN 0 f = sumN 0 (fun _ => (0 : ℝ)) := by
            apply sumN_ext
            intro i hi
            exact False.elim ((Nat.not_lt_zero i) hi)
          _ = 0 := sumN_zero 0
      rw [h0]
  | succ n ih =>
      have hprev : 0 ≤ sumN n f :=
        ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      have hlast : 0 ≤ f n := hf n (Nat.lt_succ_self n)
      have hstep : sumN (n + 1) f = sumN n f + f n := by
        simp only [sumN, add_comm]
      rw [hstep]
      exact add_nonneg hprev hlast

theorem v0168_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq rho_q : ℕ → ℝ) (tau xi C_bound : ℝ)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hw_sum : sumN Q wq = 1)
    (hrho_le : ∀ q, q < Q → rho_q q ≤ C_bound) :
    ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2)
    ∧ sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
  constructor
  · ring
  · have hnonneg : ∀ q, q < Q →
        0 ≤ wq q * C_bound - wq q * rho_q q := by
      intro q hq
      have hw := hw_nonneg q hq
      have hr := hrho_le q hq
      have hm : 0 ≤ wq q * (C_bound - rho_q q) :=
        mul_nonneg hw (sub_nonneg.mpr hr)
      calc
        0 ≤ wq q * (C_bound - rho_q q) := hm
        _ = wq q * C_bound - wq q * rho_q q := by ring
    have hsum_nonneg :
        0 ≤ sumN Q (fun q => wq q * C_bound - wq q * rho_q q) :=
      step09_sumN_nonneg Q (fun q => wq q * C_bound - wq q * rho_q q) hnonneg
    have hminus :
        sumN Q (fun q => wq q * C_bound - wq q * rho_q q)
          = sumN Q (fun q => wq q * C_bound)
            - sumN Q (fun q => wq q * rho_q q) :=
      sumN_minus Q (fun q => wq q * C_bound) (fun q => wq q * rho_q q)
    have hsumC : sumN Q (fun q => wq q * C_bound) = C_bound := by
      calc
        sumN Q (fun q => wq q * C_bound) = sumN Q wq * C_bound :=
          sumN_scale_r Q C_bound wq
        _ = 1 * C_bound := by rw [hw_sum]
        _ = C_bound := by ring
    have htmp : 0 ≤ C_bound - sumN Q (fun q => wq q * rho_q q) := by
      calc
        0 ≤ sumN Q (fun q => wq q * C_bound - wq q * rho_q q) := hsum_nonneg
        _ = sumN Q (fun q => wq q * C_bound)
              - sumN Q (fun q => wq q * rho_q q) := hminus
        _ = C_bound - sumN Q (fun q => wq q * rho_q q) := by rw [hsumC]
    linarith

end V0168Cert

end
