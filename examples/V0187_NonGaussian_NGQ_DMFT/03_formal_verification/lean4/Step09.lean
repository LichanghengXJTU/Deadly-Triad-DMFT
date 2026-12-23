import DMFTFoundations

noncomputable section

namespace V0187Cert

open DMFTFoundations

theorem v0187_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ) (wq xi tau rho : ℕ → ℝ) (Btau Cbound : ℝ)
    (hweights : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hB_nonneg : 0 ≤ Btau)
    (htau_bound : ∀ q, q < Q → |tau q| ≤ Btau)
    (hrho_pos : ∀ q, q < Q → 0 < rho q)
    (hrho_log : ∀ q, q < Q →
      Real.log (rho q) =
        Real.log (5 / 4 : ℝ) -
          (9 / 32 : ℝ) * (xi q + (25 / 9 : ℝ) * tau q) ^ 2 +
          (25 / 18 : ℝ) * (tau q) ^ 2)
    (hbound : (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2) ≤ Cbound) :
    (∀ x t : ℝ,
      (1 / 2 : ℝ) * x ^ 2 - (25 / 32 : ℝ) * (x + t) ^ 2 =
        - (9 / 32 : ℝ) * (x + (25 / 9 : ℝ) * t) ^ 2 +
          (25 / 18 : ℝ) * t ^ 2) ∧
    sumN Q (fun q => wq q * rho q) ≤ Cbound := by
  constructor
  · intro x t
    ring
  · have h_mono : ∀ (n : ℕ) (f g : ℕ → ℝ),
        (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
      intro n
      induction n with
      | zero =>
          intro f g _
          simp [sumN]
      | succ n ih =>
          intro f g hfg
          have hrec : sumN n f ≤ sumN n g :=
            ih f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
          have hn : f n ≤ g n := hfg n (Nat.lt_succ_self n)
          calc
            sumN (n + 1) f = sumN n f + f n := by simp [sumN]
            _ ≤ sumN n g + g n := add_le_add hrec hn
            _ = sumN (n + 1) g := by simp [sumN]
    have hrho_le : ∀ q, q < Q →
        rho q ≤ (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2) := by
      intro q hq
      have hpos : 0 < rho q := hrho_pos q hq
      have hsq_tau : (tau q) ^ 2 ≤ Btau ^ 2 := by
        have hlow : -Btau ≤ tau q := (abs_le.mp (htau_bound q hq)).1
        have hhigh : tau q ≤ Btau := (abs_le.mp (htau_bound q hq)).2
        have h1 : 0 ≤ Btau - tau q := by linarith
        have h2 : 0 ≤ Btau + tau q := by linarith
        have hprod : 0 ≤ (Btau - tau q) * (Btau + tau q) :=
          mul_nonneg h1 h2
        nlinarith
      have htau_term :
          (25 / 18 : ℝ) * (tau q) ^ 2 ≤ (25 / 18 : ℝ) * Btau ^ 2 := by
        exact mul_le_mul_of_nonneg_left hsq_tau (by norm_num)
      have hsq_nonneg : 0 ≤ (xi q + (25 / 9 : ℝ) * tau q) ^ 2 :=
        sq_nonneg _
      have hnegterm :
          0 ≤ (9 / 32 : ℝ) * (xi q + (25 / 9 : ℝ) * tau q) ^ 2 :=
        mul_nonneg (by norm_num) hsq_nonneg
      have harg :
          Real.log (5 / 4 : ℝ) -
              (9 / 32 : ℝ) * (xi q + (25 / 9 : ℝ) * tau q) ^ 2 +
              (25 / 18 : ℝ) * (tau q) ^ 2 ≤
            Real.log (5 / 4 : ℝ) + (25 / 18 : ℝ) * Btau ^ 2 := by
        linarith
      have he :
          Real.exp (Real.log (5 / 4 : ℝ) -
              (9 / 32 : ℝ) * (xi q + (25 / 9 : ℝ) * tau q) ^ 2 +
              (25 / 18 : ℝ) * (tau q) ^ 2) ≤
            Real.exp (Real.log (5 / 4 : ℝ) + (25 / 18 : ℝ) * Btau ^ 2) :=
        Real.exp_le_exp.mpr harg
      have hright :
          Real.exp (Real.log (5 / 4 : ℝ) + (25 / 18 : ℝ) * Btau ^ 2) =
            (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]
      calc
        rho q = Real.exp (Real.log (rho q)) := (Real.exp_log hpos).symm
        _ = Real.exp (Real.log (5 / 4 : ℝ) -
                (9 / 32 : ℝ) * (xi q + (25 / 9 : ℝ) * tau q) ^ 2 +
                (25 / 18 : ℝ) * (tau q) ^ 2) := by rw [hrho_log q hq]
        _ ≤ Real.exp (Real.log (5 / 4 : ℝ) + (25 / 18 : ℝ) * Btau ^ 2) := he
        _ = (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2) := hright
    have hterm_le : ∀ q, q < Q →
        wq q * rho q ≤
          wq q * ((5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2)) := by
      intro q hq
      exact mul_le_mul_of_nonneg_left (hrho_le q hq) (hw_nonneg q hq)
    have hsum_le :
        sumN Q (fun q => wq q * rho q) ≤
          sumN Q (fun q => wq q * ((5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2))) :=
      h_mono Q (fun q => wq q * rho q)
        (fun q => wq q * ((5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2)))
        hterm_le
    have hsum_eq :
        sumN Q (fun q => wq q * ((5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2))) =
          (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2) := by
      rw [sumN_scale_r Q ((5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2)) wq,
        hweights, one_mul]
    calc
      sumN Q (fun q => wq q * rho q) ≤
          sumN Q (fun q => wq q * ((5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2))) :=
        hsum_le
      _ = (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * Btau ^ 2) := hsum_eq
      _ ≤ Cbound := hbound

end V0187Cert

end
