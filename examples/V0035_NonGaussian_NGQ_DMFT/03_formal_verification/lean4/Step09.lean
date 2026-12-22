import DMFTFoundations

noncomputable section

namespace V0035Cert

open DMFTFoundations

def Step09_canonical_log_weight (tau xi : ℝ) : ℝ :=
  (1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2

def Step09_canonical_completed_log_weight (tau xi : ℝ) : ℝ :=
  (-(9 / 32)) * (xi + (25 / 9) * tau) ^ 2 + (25 / 18) * tau ^ 2

def Step09_rho_q (sig_pi sig_mu : ℝ) (tau_q xi_q : ℕ → ℝ) (q : ℕ) : ℝ :=
  rho_compact_R sig_pi sig_mu (tau_q q) (xi_q q)

theorem v0035_ngq_step09_compact_measure_pole_elimination
    (Q : ℕ)
    (sig_pi sig_mu tau xi : ℝ)
    (tau_q xi_q : ℕ → ℝ)
    (wq : ℕ → ℝ)
    (C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho : ∀ q, q < Q →
      Step09_rho_q sig_pi sig_mu tau_q xi_q q ≤ C_bound) :
    Step09_canonical_log_weight tau xi =
      Step09_canonical_completed_log_weight tau xi ∧
    sumN Q (fun q => wq q * Step09_rho_q sig_pi sig_mu tau_q xi_q q) ≤ C_bound := by
  constructor
  · unfold Step09_canonical_log_weight Step09_canonical_completed_log_weight
    ring
  · have hpoint : ∀ q, q < Q →
        wq q * Step09_rho_q sig_pi sig_mu tau_q xi_q q ≤ wq q * C_bound := by
      intro q hq
      exact mul_le_mul_of_nonneg_left (hrho q hq) (hw_nonneg q hq)
    have hsum_le_all : ∀ n : ℕ,
        (∀ q, q < n →
          wq q * Step09_rho_q sig_pi sig_mu tau_q xi_q q ≤ wq q * C_bound) →
        sumN n (fun q => wq q * Step09_rho_q sig_pi sig_mu tau_q xi_q q) ≤
          sumN n (fun q => wq q * C_bound) := by
      intro n
      induction n with
      | zero =>
          intro _
          simp [sumN]
      | succ n ih =>
          intro hle
          have hprev : ∀ q, q < n →
              wq q * Step09_rho_q sig_pi sig_mu tau_q xi_q q ≤ wq q * C_bound :=
            fun q hq => hle q (Nat.lt_succ_of_lt hq)
          have hleft := ih hprev
          have hright := hle n (Nat.lt_succ_self n)
          simp only [sumN]
          linarith [hleft, hright]
    have hsum_le :
        sumN Q (fun q => wq q * Step09_rho_q sig_pi sig_mu tau_q xi_q q) ≤
          sumN Q (fun q => wq q * C_bound) :=
      hsum_le_all Q hpoint
    have hupper_eq : sumN Q (fun q => wq q * C_bound) = C_bound := by
      rw [sumN_scale_r Q C_bound wq, hsum]
      ring
    exact le_trans hsum_le (le_of_eq hupper_eq)

end V0035Cert
