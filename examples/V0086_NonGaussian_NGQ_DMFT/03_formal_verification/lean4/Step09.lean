import DMFTFoundations

noncomputable section

namespace V0086Cert

open DMFTFoundations

theorem v0086_ngq_step09_compact_measure_pole_elimination
    (Q B : ℕ)
    (sig_pi sig_mu0 tau xi : ℝ)
    (P : Param3) (rho : Vec)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hw : ∀ i, i < Q → 0 ≤ P.p_pi i)
    (hrho : ∀ i, i < Q → 0 < rho i ∧ rho i ≤ 1 / (1 - (1 / 4))) :
    ((1 : ℝ) / (1 - (1 / 4)) = 4 / 3) ∧
    (0 < rho_mix_from_densities (1 / 4) tau xi sig_pi sig_mu0 (tau + xi) ∧
      rho_mix_from_densities (1 / 4) tau xi sig_pi sig_mu0 (tau + xi) ≤
        1 / (1 - (1 / 4))) ∧
    (sumN Q (fun i => P.p_pi i * (rho i) ^ 2) ≤
      (1 / (1 - (1 / 4))) * sumN Q (fun i => P.p_pi i * rho i)) ∧
    ((1 / (1 - (1 / 4))) ^ (2 * B) = (4 / 3) ^ (2 * B)) := by
  let c : ℝ := 1 / (1 - (1 / 4))
  have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    (1 / 4) tau xi sig_pi sig_mu0 (tau + xi)
    (by norm_num) (by norm_num) hspi hsmu0
  dsimp only at h43
  have hc : c = 4 / 3 := by
    dsimp [c]
    exact h43.2.2.1
  have hpoint : ∀ i, i < Q → P.p_pi i * (rho i) ^ 2 ≤ c * (P.p_pi i * rho i) := by
    intro i hi
    have hwi : 0 ≤ P.p_pi i := hw i hi
    have hpos : 0 < rho i := (hrho i hi).1
    have hle : rho i ≤ c := by
      dsimp [c]
      exact (hrho i hi).2
    have hsq : (rho i) ^ 2 ≤ c * rho i := by
      have htmp : rho i * rho i ≤ rho i * c :=
        mul_le_mul_of_nonneg_left hle hpos.le
      rw [pow_two]
      calc
        rho i * rho i ≤ rho i * c := htmp
        _ = c * rho i := by ring
    calc
      P.p_pi i * (rho i) ^ 2 ≤ P.p_pi i * (c * rho i) :=
        mul_le_mul_of_nonneg_left hsq hwi
      _ = c * (P.p_pi i * rho i) := by ring
  have sumN_le_pointwise : ∀ (n : ℕ) (u v : ℕ → ℝ),
      (∀ i, i < n → u i ≤ v i) → sumN n u ≤ sumN n v := by
    intro n
    induction n with
    | zero =>
        intro u v huv
        simp [sumN]
    | succ n ih =>
        intro u v huv
        have hprev : sumN n u ≤ sumN n v :=
          ih u v (fun i hi => huv i (Nat.lt_succ_of_lt hi))
        have hlast : u n ≤ v n := huv n (Nat.lt_succ_self n)
        simp only [sumN]
        linarith
  have hsum_le : sumN Q (fun i => P.p_pi i * (rho i) ^ 2) ≤
      sumN Q (fun i => c * (P.p_pi i * rho i)) :=
    sumN_le_pointwise Q
      (fun i => P.p_pi i * (rho i) ^ 2)
      (fun i => c * (P.p_pi i * rho i))
      hpoint
  have hscale : sumN Q (fun i => c * (P.p_pi i * rho i)) =
      c * sumN Q (fun i => P.p_pi i * rho i) :=
    sumN_scale_l Q c (fun i => P.p_pi i * rho i)
  have hmain : sumN Q (fun i => P.p_pi i * (rho i) ^ 2) ≤
      c * sumN Q (fun i => P.p_pi i * rho i) :=
    le_trans hsum_le (le_of_eq hscale)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact h43.2.2.1
  · exact h43.2.1
  · simpa [c] using hmain
  · simpa [c] using congrArg (fun x : ℝ => x ^ (2 * B)) hc

end V0086Cert
