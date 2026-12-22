import DMFTFoundations

noncomputable section

namespace V0111Cert

open DMFTFoundations

def Step09_rho (L : ℝ) : ℝ :=
  L / ((3 / 4 : ℝ) * L + (1 / 4 : ℝ))

def Step09_prod : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | n+1, f => Step09_prod n f * f n

theorem v0111_ngq_step09_compact_measure_pole_elimination
    (B : ℕ) (m_pi m_mu0 sig_pi sig_mu0 a L : ℝ)
    (Lseq : ℕ → ℝ) (Q : ℕ → ℝ)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hL : 0 < L)
    (hLseq : ∀ b, b < B → 0 < Lseq b)
    (hQ : ∀ b, b < B → 0 ≤ Q b) :
    (0 < rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a ∧
      rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a ≤ (4 / 3 : ℝ)) ∧
    (mu_mix_pdf (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a *
        rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a =
        gauss_pdf m_pi sig_pi a ∧
      mu_mix_pdf (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a *
        (rho_mix_from_densities (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a) ^ 2 ≤
        (4 / 3 : ℝ) * gauss_pdf m_pi sig_pi a) ∧
    ((0 : ℝ) < (3 / 4 : ℝ) * L + (1 / 4 : ℝ) ∧
      0 < Step09_rho L ∧ Step09_rho L ≤ (4 / 3 : ℝ)) ∧
    ((4 / 3 : ℝ) - Step09_rho L =
        (1 / 4 : ℝ) / ((3 / 4 : ℝ) * ((3 / 4 : ℝ) * L + (1 / 4 : ℝ))) ∧
      0 < (4 / 3 : ℝ) - Step09_rho L) ∧
    (sumN B (fun b => Q b * (Step09_rho (Lseq b)) ^ 2) ≤
      (4 / 3 : ℝ) ^ 2 * sumN B Q) ∧
    (Step09_prod B (fun b => (Step09_rho (Lseq b)) ^ 2) ≤
      (4 / 3 : ℝ) ^ (2 * B)) := by
  have h43 := eq43_behavior_B_mixture_importance_ratio_and_tight_bound
    (1 / 4 : ℝ) m_pi m_mu0 sig_pi sig_mu0 a
    (by norm_num) (by norm_num) hspi hsmu0
  dsimp only at h43
  rcases h43 with ⟨hrat, hbnd, hcanon, hmrho, hmrho2⟩
  have hcoef : (1 : ℝ) / (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ) := by norm_num
  rw [hcoef] at hbnd
  rw [hcoef] at hmrho2

  have hdiff_gen : ∀ x : ℝ, 0 < x →
      (4 / 3 : ℝ) - Step09_rho x =
        (1 / 4 : ℝ) / ((3 / 4 : ℝ) * ((3 / 4 : ℝ) * x + (1 / 4 : ℝ))) := by
    intro x hx
    have hdx : (0 : ℝ) < (3 / 4 : ℝ) * x + (1 / 4 : ℝ) := by linarith
    have hdx_ne : (3 / 4 : ℝ) * x + (1 / 4 : ℝ) ≠ 0 := ne_of_gt hdx
    have hfac_ne : (3 / 4 : ℝ) * ((3 / 4 : ℝ) * x + (1 / 4 : ℝ)) ≠ 0 := by
      exact mul_ne_zero (by norm_num) hdx_ne
    unfold Step09_rho
    field_simp [hdx_ne, hfac_ne]
    ring

  have hden : (0 : ℝ) < (3 / 4 : ℝ) * L + (1 / 4 : ℝ) := by linarith
  have hdiff : (4 / 3 : ℝ) - Step09_rho L =
      (1 / 4 : ℝ) / ((3 / 4 : ℝ) * ((3 / 4 : ℝ) * L + (1 / 4 : ℝ))) :=
    hdiff_gen L hL
  have hrho_pos : 0 < Step09_rho L := by
    unfold Step09_rho
    exact div_pos hL hden
  have hdiff_pos : 0 < (4 / 3 : ℝ) - Step09_rho L := by
    rw [hdiff]
    exact div_pos (by norm_num) (mul_pos (by norm_num) hden)
  have hrho_le : Step09_rho L ≤ (4 / 3 : ℝ) := by linarith

  have hseq_bound : ∀ b, b < B →
      0 < Step09_rho (Lseq b) ∧ Step09_rho (Lseq b) ≤ (4 / 3 : ℝ) := by
    intro b hb
    have hLb := hLseq b hb
    have hdb : (0 : ℝ) < (3 / 4 : ℝ) * Lseq b + (1 / 4 : ℝ) := by linarith
    have hpb : 0 < Step09_rho (Lseq b) := by
      unfold Step09_rho
      exact div_pos hLb hdb
    have hdiffb : (4 / 3 : ℝ) - Step09_rho (Lseq b) =
        (1 / 4 : ℝ) / ((3 / 4 : ℝ) * ((3 / 4 : ℝ) * Lseq b + (1 / 4 : ℝ))) :=
      hdiff_gen (Lseq b) hLb
    have hdiffpb : 0 < (4 / 3 : ℝ) - Step09_rho (Lseq b) := by
      rw [hdiffb]
      exact div_pos (by norm_num) (mul_pos (by norm_num) hdb)
    exact ⟨hpb, by linarith⟩

  have hseq_sq : ∀ b, b < B →
      (0 : ℝ) ≤ (Step09_rho (Lseq b)) ^ 2 ∧
      (Step09_rho (Lseq b)) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by
    intro b hb
    have hbnds := hseq_bound b hb
    have hnonneg : (0 : ℝ) ≤ (Step09_rho (Lseq b)) ^ 2 := sq_nonneg _
    have hgap : 0 ≤ ((4 / 3 : ℝ) - Step09_rho (Lseq b)) *
        ((4 / 3 : ℝ) + Step09_rho (Lseq b)) := by
      exact mul_nonneg (by linarith [hbnds.2]) (by linarith [hbnds.1])
    have hgap_eq : ((4 / 3 : ℝ) - Step09_rho (Lseq b)) *
        ((4 / 3 : ℝ) + Step09_rho (Lseq b)) =
        (4 / 3 : ℝ) ^ 2 - (Step09_rho (Lseq b)) ^ 2 := by ring
    rw [hgap_eq] at hgap
    exact ⟨hnonneg, by linarith⟩

  have hsum_mono : ∀ (n : ℕ) (f g : ℕ → ℝ),
      (∀ i, i < n → f i ≤ g i) → sumN n f ≤ sumN n g := by
    intro n
    induction n with
    | zero =>
        intro f g hfg
        simp [sumN]
    | succ n ih =>
        intro f g hfg
        have hprev : sumN n f ≤ sumN n g :=
          ih f g (fun i hi => hfg i (Nat.lt_trans hi (Nat.lt_succ_self n)))
        have hlast : f n ≤ g n := hfg n (Nat.lt_succ_self n)
        have hstep : sumN n f + f n ≤ sumN n g + g n := add_le_add hprev hlast
        simpa [sumN] using hstep

  have hterm : ∀ b, b < B →
      Q b * (Step09_rho (Lseq b)) ^ 2 ≤ Q b * (4 / 3 : ℝ) ^ 2 := by
    intro b hb
    exact mul_le_mul_of_nonneg_left (hseq_sq b hb).2 (hQ b hb)

  have hweighted :
      sumN B (fun b => Q b * (Step09_rho (Lseq b)) ^ 2) ≤
        (4 / 3 : ℝ) ^ 2 * sumN B Q := by
    have hsum1 := hsum_mono B
      (fun b => Q b * (Step09_rho (Lseq b)) ^ 2)
      (fun b => Q b * (4 / 3 : ℝ) ^ 2) hterm
    have hsum_eq : sumN B (fun b => Q b * (4 / 3 : ℝ) ^ 2) =
        (4 / 3 : ℝ) ^ 2 * sumN B Q := by
      calc
        sumN B (fun b => Q b * (4 / 3 : ℝ) ^ 2)
            = sumN B (fun b => (4 / 3 : ℝ) ^ 2 * Q b) := by
                apply sumN_ext
                intro i hi
                ring
        _ = (4 / 3 : ℝ) ^ 2 * sumN B Q := sumN_scale_l B ((4 / 3 : ℝ) ^ 2) Q
    rw [hsum_eq] at hsum1
    exact hsum1

  have hprod_nonneg_aux : ∀ n, n ≤ B →
      0 ≤ Step09_prod n (fun b => (Step09_rho (Lseq b)) ^ 2) := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [Step09_prod]
    | succ n ih =>
        intro hn
        have hn_le : n ≤ B := Nat.le_trans (Nat.le_succ n) hn
        have hn_lt : n < B := Nat.lt_of_succ_le hn
        have hprev_nonneg := ih hn_le
        have hlast_nonneg := (hseq_sq n hn_lt).1
        simpa [Step09_prod] using mul_nonneg hprev_nonneg hlast_nonneg

  have hprod_aux : ∀ n, n ≤ B →
      Step09_prod n (fun b => (Step09_rho (Lseq b)) ^ 2) ≤
        ((4 / 3 : ℝ) ^ 2) ^ n := by
    intro n
    induction n with
    | zero =>
        intro _
        simp [Step09_prod, pow_zero]
    | succ n ih =>
        intro hn
        have hn_le : n ≤ B := Nat.le_trans (Nat.le_succ n) hn
        have hn_lt : n < B := Nat.lt_of_succ_le hn
        have hprev := ih hn_le
        have hlast := (hseq_sq n hn_lt).2
        have hlast_nonneg := (hseq_sq n hn_lt).1
        have hprevRHS_nonneg : 0 ≤ ((4 / 3 : ℝ) ^ 2) ^ n := by
          exact pow_nonneg (sq_nonneg (4 / 3 : ℝ)) n
        have hmul := mul_le_mul hprev hlast hlast_nonneg hprevRHS_nonneg
        simpa [Step09_prod, pow_succ] using hmul

  have hprod_final :
      Step09_prod B (fun b => (Step09_rho (Lseq b)) ^ 2) ≤
        (4 / 3 : ℝ) ^ (2 * B) := by
    have hB := hprod_aux B (le_refl B)
    calc
      Step09_prod B (fun b => (Step09_rho (Lseq b)) ^ 2)
          ≤ ((4 / 3 : ℝ) ^ 2) ^ B := hB
      _ = (4 / 3 : ℝ) ^ (2 * B) := by
          exact (pow_mul (4 / 3 : ℝ) 2 B).symm

  exact ⟨hbnd, ⟨hmrho, hmrho2⟩, ⟨hden, hrho_pos, hrho_le⟩,
    ⟨hdiff, hdiff_pos⟩, hweighted, hprod_final⟩

end V0111Cert
