import DMFTFoundations

noncomputable section

namespace V0126Cert

open DMFTFoundations

theorem v0126_ngq_step09_compact_measure_pole_elimination
    (N B : ℕ) (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ)
    (a bAct : ℕ → ℝ) (Q : Vec)
    (heps : eps = 1 / 4)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hQ : ∀ i, i < N → 0 ≤ Q i) :
    (1 / (1 - eps) = 4 / 3) ∧
    (∀ i, i < N →
      0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i) ∧
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i) ≤ 4 / 3) ∧
    (∀ b, b < B →
      0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (bAct b) ∧
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (bAct b) ≤ 4 / 3) ∧
    (sumN N (fun i =>
      Q i * (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i)) ^ 2) ≤
      (4 / 3 : ℝ) * sumN N (fun i =>
        Q i * rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (a i))) ∧
    (Finset.prod (Finset.range B) (fun b =>
      rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (bAct b)) ≤
      (4 / 3 : ℝ) ^ B) ∧
    (Finset.prod (Finset.range B) (fun b =>
      (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 (bAct b)) ^ 2) ≤
      (4 / 3 : ℝ) ^ (2 * B)) := by
  rw [heps]
  have hc_div : (1 : ℝ) / (1 - 1 / 4) = 4 / 3 := by norm_num
  have rho_bound : ∀ x : ℝ,
      0 < rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 x ∧
      rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 x ≤ 4 / 3 := by
    intro x
    have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
      (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 x
      (by norm_num) (by norm_num) hspi hsmu0
    dsimp only at h43
    have hb := h43.2.1
    have hle : rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 x ≤ 4 / 3 := by
      norm_num at hb
      exact hb.2
    exact ⟨hb.1, hle⟩
  have sumN_le_sumN : ∀ (m : ℕ) (f g : ℕ → ℝ),
      (∀ i, i < m → f i ≤ g i) → sumN m f ≤ sumN m g := by
    intro m
    induction m with
    | zero =>
        intro f g hfg
        simp [sumN]
    | succ k ih =>
        intro f g hfg
        simp [sumN]
        have hlast : f k ≤ g k := hfg k (Nat.lt_succ_self k)
        have hrest : sumN k f ≤ sumN k g :=
          ih f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi))
        linarith
  refine ⟨hc_div, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact rho_bound (a i)
  · intro b hb
    exact rho_bound (bAct b)
  · have hsumle :
        sumN N (fun i => Q i *
          (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i)) ^ 2) ≤
        sumN N (fun i => (4 / 3 : ℝ) * (Q i *
          rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i))) := by
      apply sumN_le_sumN N
      intro i hi
      have hp : 0 < rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i) :=
        (rho_bound (a i)).1
      have hle : rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i) ≤ 4 / 3 :=
        (rho_bound (a i)).2
      have hsq :
          (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i)) ^ 2 ≤
          (4 / 3 : ℝ) *
            rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i) := by
        have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hp)
        simpa [pow_two] using hmul
      calc
        Q i * (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i)) ^ 2
            ≤ Q i * ((4 / 3 : ℝ) *
              rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i)) :=
              mul_le_mul_of_nonneg_left hsq (hQ i hi)
        _ = (4 / 3 : ℝ) * (Q i *
              rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i)) := by
              ring
    have hscale :
        sumN N (fun i => (4 / 3 : ℝ) * (Q i *
          rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i))) =
        (4 / 3 : ℝ) * sumN N (fun i => Q i *
          rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i)) := by
      exact sumN_scale_l N (4 / 3 : ℝ) (fun i => Q i *
        rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (a i))
    rw [hscale] at hsumle
    exact hsumle
  · have hprod :
        Finset.prod (Finset.range B) (fun b =>
          rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b)) ≤
        Finset.prod (Finset.range B) (fun _ => (4 / 3 : ℝ)) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro b hb
        exact le_of_lt (rho_bound (bAct b)).1
      · intro b hb
        exact (rho_bound (bAct b)).2
    calc
      Finset.prod (Finset.range B) (fun b =>
          rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b))
          ≤ Finset.prod (Finset.range B) (fun _ => (4 / 3 : ℝ)) := hprod
      _ = (4 / 3 : ℝ) ^ B := by simp
  · have hprodSq :
        Finset.prod (Finset.range B) (fun b =>
          (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b)) ^ 2) ≤
        Finset.prod (Finset.range B) (fun _ => ((4 / 3 : ℝ) ^ 2)) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro b hb
        exact pow_nonneg (le_of_lt (rho_bound (bAct b)).1) 2
      · intro b hb
        have hp : 0 < rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b) :=
          (rho_bound (bAct b)).1
        have hle : rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b) ≤ 4 / 3 :=
          (rho_bound (bAct b)).2
        have hsub : 0 ≤ (4 / 3 : ℝ) -
            rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b) := by
          linarith
        have hsum : 0 ≤ (4 / 3 : ℝ) +
            rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b) := by
          linarith
        have hmul : 0 ≤ ((4 / 3 : ℝ) -
            rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b)) *
            ((4 / 3 : ℝ) +
            rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b)) :=
          mul_nonneg hsub hsum
        have hdiff : (4 / 3 : ℝ) ^ 2 -
              (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b)) ^ 2 =
            ((4 / 3 : ℝ) -
                rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b)) *
              ((4 / 3 : ℝ) +
                rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b)) := by
          ring
        nlinarith [hmul, hdiff]
    calc
      Finset.prod (Finset.range B) (fun b =>
          (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 (bAct b)) ^ 2)
          ≤ Finset.prod (Finset.range B) (fun _ => ((4 / 3 : ℝ) ^ 2)) := hprodSq
      _ = ((4 / 3 : ℝ) ^ 2) ^ B := by simp
      _ = (4 / 3 : ℝ) ^ (2 * B) := by rw [pow_mul]

end V0126Cert
