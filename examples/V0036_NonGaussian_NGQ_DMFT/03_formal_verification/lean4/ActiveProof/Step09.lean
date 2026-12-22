import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

lemma step09_sumN_nonneg (n : ℕ) (f : ℕ → ℝ) :
    (∀ i, i < n → 0 ≤ f i) → 0 ≤ sumN n f := by
  induction n with
  | zero =>
      intro hf
      simp [sumN]
  | succ k ih =>
      intro hf
      have hprev : 0 ≤ sumN k f :=
        ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
      have hlast : 0 ≤ f k := hf k (Nat.lt_succ_self k)
      simp only [sumN]
      linarith

theorem v0036_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (B_tau C_bound : ℝ)
    (wq tau_q xi_q : ℕ → ℝ)
    (hw_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (h_abs_tau : ∀ q, q < Q → |tau_q q| ≤ B_tau)
    (h_rho_formula : ∀ q, q < Q →
      rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau_q q) (xi_q q)
        = (5 / 4 : ℝ) * Real.exp
            ((1 / 2 : ℝ) * (xi_q q) ^ 2
              - (25 / 32 : ℝ) * (xi_q q + tau_q q) ^ 2))
    (hC_bound : C_bound =
      (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * B_tau ^ 2)) :
    (∀ (xi tau : ℝ),
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧ sumN Q (fun q =>
        wq q * rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau_q q) (xi_q q))
        ≤ C_bound := by
  constructor
  · intro xi tau
    ring
  · have hcomp : ∀ (xi tau : ℝ),
        (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
          = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
            + (25 / 18 : ℝ) * tau ^ 2 := by
      intro xi tau
      ring
    have hpoint : ∀ q, q < Q →
        rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau_q q) (xi_q q) ≤ C_bound := by
      intro q hq
      have habs : |tau_q q| ≤ B_tau := h_abs_tau q hq
      have hBnonneg : 0 ≤ B_tau :=
        le_trans (abs_nonneg (tau_q q)) habs
      have hBsub : 0 ≤ B_tau - |tau_q q| := by
        linarith
      have hBplus : 0 ≤ B_tau + |tau_q q| := by
        linarith [abs_nonneg (tau_q q)]
      have hprod :
          0 ≤ (B_tau - |tau_q q|) * (B_tau + |tau_q q|) :=
        mul_nonneg hBsub hBplus
      have h_abs_sq : |tau_q q| ^ 2 ≤ B_tau ^ 2 := by
        nlinarith [hprod]
      have htau_sq : (tau_q q) ^ 2 ≤ B_tau ^ 2 := by
        simpa [sq_abs] using h_abs_sq
      have hEbase :
          (1 / 2 : ℝ) * (xi_q q) ^ 2
              - (25 / 32 : ℝ) * (xi_q q + tau_q q) ^ 2
            ≤ (25 / 18 : ℝ) * (tau_q q) ^ 2 := by
        rw [hcomp (xi_q q) (tau_q q)]
        have hsq :
            0 ≤ (xi_q q + (25 / 9 : ℝ) * tau_q q) ^ 2 :=
          sq_nonneg _
        have hterm :
            0 ≤ (9 / 32 : ℝ) *
                (xi_q q + (25 / 9 : ℝ) * tau_q q) ^ 2 :=
          mul_nonneg (by norm_num) hsq
        nlinarith [hterm]
      have hE_le :
          (1 / 2 : ℝ) * (xi_q q) ^ 2
              - (25 / 32 : ℝ) * (xi_q q + tau_q q) ^ 2
            ≤ (25 / 18 : ℝ) * B_tau ^ 2 := by
        have hmul :
            (25 / 18 : ℝ) * (tau_q q) ^ 2
              ≤ (25 / 18 : ℝ) * B_tau ^ 2 :=
          mul_le_mul_of_nonneg_left htau_sq (by norm_num)
        exact le_trans hEbase hmul
      have hexp_le :
          Real.exp ((1 / 2 : ℝ) * (xi_q q) ^ 2
              - (25 / 32 : ℝ) * (xi_q q + tau_q q) ^ 2)
            ≤ Real.exp ((25 / 18 : ℝ) * B_tau ^ 2) :=
        Real.exp_le_exp.mpr hE_le
      calc
        rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau_q q) (xi_q q)
            = (5 / 4 : ℝ) * Real.exp
                ((1 / 2 : ℝ) * (xi_q q) ^ 2
                  - (25 / 32 : ℝ) * (xi_q q + tau_q q) ^ 2) :=
              h_rho_formula q hq
        _ ≤ (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * B_tau ^ 2) :=
              mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        _ = C_bound := by
              rw [hC_bound]
    let rho_q : ℕ → ℝ := fun q =>
      rho_compact_R (4 / 5 : ℝ) (1 : ℝ) (tau_q q) (xi_q q)
    let slack : ℕ → ℝ := fun q => wq q * (C_bound - rho_q q)
    have hslack_nonneg : ∀ q, q < Q → 0 ≤ slack q := by
      intro q hq
      have hle : rho_q q ≤ C_bound := hpoint q hq
      have hCsub : 0 ≤ C_bound - rho_q q := by
        linarith
      exact mul_nonneg (hw_nonneg q hq) hCsub
    have hslack_sum_nonneg : 0 ≤ sumN Q slack :=
      step09_sumN_nonneg Q slack hslack_nonneg
    have hweighted_eq :
        sumN Q (fun q => wq q * rho_q q)
          = C_bound - sumN Q slack := by
      have hdiff :
          (fun q => wq q * rho_q q)
            = fun q => (fun i => wq i * C_bound) q - slack q := by
        funext q
        dsimp only [slack]
        ring
      calc
        sumN Q (fun q => wq q * rho_q q)
            = sumN Q
                (fun q => (fun i => wq i * C_bound) q - slack q) := by
                rw [hdiff]
        _ = sumN Q (fun i => wq i * C_bound) - sumN Q slack := by
              rw [sumN_minus Q (fun i => wq i * C_bound) slack]
        _ = sumN Q wq * C_bound - sumN Q slack := by
              rw [sumN_scale_r Q C_bound wq]
        _ = C_bound - sumN Q slack := by
              rw [hw_sum]
              ring
    have hfinal : sumN Q (fun q => wq q * rho_q q) ≤ C_bound := by
      rw [hweighted_eq]
      linarith [hslack_sum_nonneg]
    simpa [rho_q] using hfinal

end V0036Cert
