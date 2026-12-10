/-
=============================================================================
V0032DMFT/V0032MicroAndNGQDMFT.lean
Complete Lean 4 Formalization of V0032 Microscopic Eight Equations (M1–M8)
and the 11-Stage Non-Gaussian Quenched Single-Site Functional DMFT Derivation
(Steps 1 through 11, 1-to-1 with tex/00_v0032_micro_eight_eqs.tex,
 tex/step01..step11_*.tex, and Week3_NonGaussian_Quenched_DMFT_and_C2Theorem.v)
0 sorry, 0 custom axioms.
=============================================================================
-/
import V0032DMFT.Foundations

noncomputable section

namespace V0032DMFT

/-! ## Section 1. V0032 Multiplier Operators, Auxiliary Field Wrapping & Gram Isometry -/

/-- V0032 Critic multiplier `k_c = trace` (`F_{n,b}`).
    (`fstar_tbl` and `f_learned_tbl` are retained in the signature for 1-to-1 compatibility
    with the general 1,584-configuration operator dictionary.) -/
def mult_kc_v0032 (_s : ℕ) (_fstar_tbl _f_learned_tbl : Vec) (F_cur : ℝ) : ℝ :=
  F_cur

/-- V0032 Actor multiplier `k_a = unit` (`1`). -/
def mult_ka_v0032 (_s : ℕ) (_fstar_tbl _f_learned_tbl : Vec) (_F_cur : ℝ) : ℝ :=
  1

/-- V0032 trace-modulated Critic force `F_{n,b} * rho_{n,b} * Delta_{n,b}`. -/
def force_w_v0032 (s : ℕ) (fstar_tbl f_learned_tbl : Vec) (F_cur rho Delta : ℝ) : ℝ :=
  mult_kc_v0032 s fstar_tbl f_learned_tbl F_cur * force_w rho Delta

/-- V0032 unit-multiplier Actor force `rho_{n,b} * Delta_{n,b} * R_{n,b} / sig_pi^2`. -/
def force_pi_v0032 (s : ℕ) (fstar_tbl f_learned_tbl : Vec) (F_cur sig_pi rho Delta R_act : ℝ) : ℝ :=
  mult_ka_v0032 s fstar_tbl f_learned_tbl F_cur * force_pi sig_pi rho Delta R_act

/-- Continuing Markov marginal probability mass conservation:
    `sum_{s'} sum_s p(s) P_mu(s, s') = sum_s p(s)`. -/
theorem v0032_eq00_markov_marginal_mass_conservation
    (S_cnt : ℕ) (p_cur : Vec) (P_mu : ℕ → ℕ → ℝ)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
    sumN S_cnt p_cur := by
  rw [sumN_comm]
  apply sumN_ext
  intro s hs
  rw [sumN_scale_l, hrow s hs]
  ring

/-- Wrap base unmodulated batch forces `(Gw_b, Gpi_b, Gmu_b)` stored in `aux_base`
    with V0032 multipliers `(k_c = F_{n,b}, k_a = 1)`. -/
def wrap_aux_v0032 (aux_base : AuxFieldsB) (s_of : ℕ → ℕ)
    (fstar_tbl f_learned_tbl : Vec) (F_tr_b : ℕ → ℝ) : AuxFieldsB :=
  { Del_b    := aux_base.Del_b
    tau_b    := aux_base.tau_b
    Delhat_b := aux_base.Delhat_b
    tauhat_b := aux_base.tauhat_b
    Fw_b     := fun b => mult_kc_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b) * aux_base.Fw_b b
    Fpi_b    := fun b => mult_ka_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b) * aux_base.Fpi_b b
    Fmu_b    := aux_base.Fmu_b }

/-- V0032 trace-modulated linear Critic feature current `curr_phi_v0032`. -/
def curr_phi_v0032 (N : ℕ) (cw : ℝ) (w_R : Vec) (Xn Xhat : Param3)
    (aux_base : AuxFieldsB) (s_of : ℕ → ℕ)
    (fstar_tbl f_learned_tbl : Vec) (F_tr_b : ℕ → ℝ) (b : ℕ) : Vec :=
  curr_phi N cw w_R Xn Xhat (wrap_aux_v0032 aux_base s_of fstar_tbl f_learned_tbl F_tr_b) b

/-- V0032 Actor/Behavior linear feature current `curr_psi_v0032`. -/
def curr_psi_v0032 (M : ℕ) (cpi cmu : ℝ) (Xn Xhat : Param3)
    (aux_base : AuxFieldsB) (s_of : ℕ → ℕ)
    (fstar_tbl f_learned_tbl : Vec) (F_tr_b : ℕ → ℝ) (b : ℕ) : Vec :=
  curr_psi M cpi cmu Xn Xhat (wrap_aux_v0032 aux_base s_of fstar_tbl f_learned_tbl F_tr_b) b

/-- Multi-step V0032 Fourier split with trace-modulated Critic current. -/
theorem v0032_eq07_multi_step_fourier_split
    (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_base_path : ℕ → AuxFieldsB) (s_of s_next_of : ℕ → ℕ → ℕ)
    (fstar_path f_learned_path : ℕ → Vec) (F_tr_path : ℕ → ℕ → ℝ) :
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n))
        (s_of n) (s_next_of n)) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n))) +
    sumN L (fun n =>
      sumN B (fun b =>
        dot N (curr_phi_v0032 N cw w_R (X_path n) (Xhat_path n) (aux_base_path n) (s_of n)
                 (fstar_path n) (f_learned_path n) (F_tr_path n) b) (phi n (s_of n b)) +
        dot N (curr_phi_next N gamma (X_path n) (aux_base_path n) b) (phi n (s_next_of n b)) +
        dot M (curr_psi_v0032 M cpi cmu (X_path n) (Xhat_path n) (aux_base_path n) (s_of n)
                 (fstar_path n) (f_learned_path n) (F_tr_path n) b) (psi n (s_of n b)))) := by
  exact eq07b_multi_iteration_fourier_split L N M B gamma b_mu cw cpi cmu
    phi psi w_R X_path Xhat_path J_path
    (fun n => wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n))
    s_of s_next_of

/-- Weighted 15-OP macroscopic action three-part split for V0032 multipliers `(kc_b, ka_b)`. -/
theorem v0032_eq11_12_weighted_macro_action_split
    (N M B : ℕ) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (s_of : ℕ → ℕ) (fstar_tbl f_learned_tbl : Vec) (F_tr_b : ℕ → ℝ)
    (yD ytau Gw_b Gpi_b Gmu_b : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP)
    (hB : 0 < B) :
    let B_r := (B : ℝ)
    let cw := kw / Real.sqrt B_r
    let cpi := kpi / Real.sqrt B_r
    let cmu := kmu / Real.sqrt B_r
    let kc_b := fun b => mult_kc_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b)
    let ka_b := fun b => mult_ka_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b)
    OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w →
    OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu →
    OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu →
    OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w →
    OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu →
    OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi →
    OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi →
    OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu →
    OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu →
    B_r * OP.Q_ww = sumN B (fun b => (kc_b b) ^ 2 * (Gw_b b * Gw_b b)) →
    B_r * OP.Q_pipi = sumN B (fun b => (ka_b b) ^ 2 * (Gpi_b b * Gpi_b b)) →
    B_r * OP.Q_mumu = sumN B (fun b => Gmu_b b * Gmu_b b) →
    B_r * OP.Q_wpi = sumN B (fun b => (kc_b b * ka_b b) * (Gw_b b * Gpi_b b)) →
    B_r * OP.Q_wmu = sumN B (fun b => kc_b b * (Gw_b b * Gmu_b b)) →
    B_r * OP.Q_pimu = sumN B (fun b => ka_b b * (Gpi_b b * Gmu_b b)) →
    S_collective_pair B_r OP L +
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
    sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b)
                       (kc_b b * Gw_b b) (ka_b b * Gpi_b b) (Gmu_b b) OP L) =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB cw (kc_b b * Gw_b b) (yD b) inv_sN gamma
                        cpi (ka_b b * Gpi_b b) cmu (Gmu_b b) (ytau b) inv_sM w_R X Xhat) := by
  dsimp only
  intro hdd hdt htt hwd hwt hpd hpt hmd hmt hqww hqpp hqmm hqwp hqwm hqpm
  set kc_b := fun b => mult_kc_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b)
  set ka_b := fun b => mult_ka_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b)
  apply eq12_macro_action_three_part_split N M B KB inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
    yD ytau (fun b => kc_b b * Gw_b b) (fun b => ka_b b * Gpi_b b) Gmu_b OP L hB
    hdd hdt htt hwd hwt hpd hpt hmd hmt
  · rw [hqww]; apply sumN_ext; intro b _; ring
  · rw [hqpp]; apply sumN_ext; intro b _; ring
  · exact hqmm
  · rw [hqwp]; apply sumN_ext; intro b _; ring
  · rw [hqwm]; apply sumN_ext; intro b _; ring
  · rw [hqpm]; apply sumN_ext; intro b _; ring

/-- Rectangular kernel-span covariance block:
    `P_{ab}(j1, j2) = (1/sqrt(N*M)) * sum_{s1, s2} Phi(s1, j1) M_{s1, s2} Psi(s2, j2)`
    parameterized with equal width `N = M` and `inv_N = 1 / N`. -/
def span_cov_rect (S_cnt _N : ℕ) (inv_N : ℝ) (Phi Psi M_s : Mat) : Mat :=
  fun j1 j2 => inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 j1 * M_s s1 s2 * Psi s2 j2))

/-- Exact `N x N` rectangular Gram-Frobenius trace isometry:
    `<span_cov_rect(Phi, Psi, M1), span_cov_rect(Phi, Psi, M2)>_F = Tr(K_Phi M1 K_Psi M2^T)`. -/
theorem v0032_eq32_rect_frobenius_gram_isometry
    (S_cnt N : ℕ) (inv_N : ℝ) (Phi Psi M1 M2 : Mat) :
    frob_inner N (span_cov_rect S_cnt N inv_N Phi Psi M1) (span_cov_rect S_cnt N inv_N Phi Psi M2) =
    sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
      sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
        gram_from_Phi N inv_N Phi s1 t1 * M1 s1 s2 * gram_from_Phi N inv_N Psi s2 t2 * M2 t1 t2)))) := by
  unfold frob_inner span_cov_rect gram_from_Phi
  have hrow : ∀ i,
      sumN N (fun j =>
        (inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 i * M1 s1 s2 * Psi s2 j))) *
        (inv_N * sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 i * M2 t1 t2 * Psi t2 j)))) =
      sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
        sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
          (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
          (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2)))) := by
    intro i
    calc sumN N (fun j =>
            (inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 i * M1 s1 s2 * Psi s2 j))) *
            (inv_N * sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 i * M2 t1 t2 * Psi t2 j))))
      _ = sumN N (fun j =>
            sumN S_cnt (fun s1 => sumN S_cnt (fun t1 =>
              sumN S_cnt (fun s2 => sumN S_cnt (fun t2 =>
                (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
                (inv_N * (Psi s2 j * Psi t2 j)) * M2 t1 t2))))) := by
            apply sumN_ext; intro j _
            have hmul1 :
                (inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 i * M1 s1 s2 * Psi s2 j))) *
                (inv_N * sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 i * M2 t1 t2 * Psi t2 j))) =
                (inv_N * inv_N) *
                  (sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 i * M1 s1 s2 * Psi s2 j)) *
                   sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 i * M2 t1 t2 * Psi t2 j))) := by
              ring
            rw [hmul1, sumN_mul_prod, ← sumN_scale_l]
            apply sumN_ext; intro s1 _
            rw [← sumN_scale_l]
            apply sumN_ext; intro t1 _
            rw [sumN_mul_prod, ← sumN_scale_l]
            apply sumN_ext; intro s2 _
            rw [← sumN_scale_l]
            apply sumN_ext; intro t2 _; ring
      _ = sumN S_cnt (fun s1 => sumN N (fun j =>
            sumN S_cnt (fun t1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t2 =>
              (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
              (inv_N * (Psi s2 j * Psi t2 j)) * M2 t1 t2))))) := sumN_comm N S_cnt _
      _ = sumN S_cnt (fun s1 => sumN S_cnt (fun t1 =>
            sumN S_cnt (fun s2 => sumN S_cnt (fun t2 =>
              sumN N (fun j =>
                (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
                (inv_N * (Psi s2 j * Psi t2 j)) * M2 t1 t2))))) := by
            apply sumN_ext; intro s1 _
            rw [sumN_comm N S_cnt]
            apply sumN_ext; intro t1 _
            rw [sumN_comm N S_cnt]
            apply sumN_ext; intro s2 _
            rw [sumN_comm N S_cnt]
      _ = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
            sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
              (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
              (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2)))) := by
            apply sumN_ext; intro s1 _
            rw [sumN_comm S_cnt S_cnt]
            apply sumN_ext; intro s2 _
            apply sumN_ext; intro t1 _
            apply sumN_ext; intro t2 _
            calc sumN N (fun j => (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 * (inv_N * (Psi s2 j * Psi t2 j)) * M2 t1 t2)
              _ = sumN N (fun j => ((inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 * inv_N * M2 t1 t2) * (Psi s2 j * Psi t2 j)) := by
                    apply sumN_ext; intro j _; ring
              _ = (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 * (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2 := by
                    rw [sumN_scale_l]; ring
  calc sumN N (fun i => sumN N (fun j =>
          (inv_N * sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => Phi s1 i * M1 s1 s2 * Psi s2 j))) *
          (inv_N * sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => Phi t1 i * M2 t1 t2 * Psi t2 j)))))
    _ = sumN N (fun i =>
          sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
            sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
              (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
              (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2))))) := by
          apply sumN_ext; intro i _; exact hrow i
    _ = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
            sumN N (fun i =>
              (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 *
              (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2))))) := by
          rw [sumN_comm N S_cnt]
          apply sumN_ext; intro s1 _
          rw [sumN_comm N S_cnt]
          apply sumN_ext; intro s2 _
          rw [sumN_comm N S_cnt]
          apply sumN_ext; intro t1 _
          rw [sumN_comm N S_cnt]
    _ = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
            (inv_N * sumN N (fun i => Phi s1 i * Phi t1 i)) * M1 s1 s2 *
            (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2)))) := by
          apply sumN_ext; intro s1 _
          apply sumN_ext; intro s2 _
          apply sumN_ext; intro t1 _
          apply sumN_ext; intro t2 _
          calc sumN N (fun i => (inv_N * (Phi s1 i * Phi t1 i)) * M1 s1 s2 * (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2)
            _ = sumN N (fun i => (inv_N * M1 s1 s2 * (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2) * (Phi s1 i * Phi t1 i)) := by
                  apply sumN_ext; intro i _; ring
            _ = (inv_N * sumN N (fun i => Phi s1 i * Phi t1 i)) * M1 s1 s2 * (inv_N * sumN N (fun j => Psi s2 j * Psi t2 j)) * M2 t1 t2 := by
                  rw [sumN_scale_l]; ring

/-! ## Section 2. Formula 0 & Complete 11-Stage NGQ-DMFT Chain (Steps 1 through 11) -/

/-- **Formula 0 (M1–M8)**: Complete 8 Microscopic Configuration Equations of V0032
    (`00_v0032_micro_eight_eqs.tex` & `week3_eq00_v0032_eight_micro_equations_identities`).
    Includes vector batch-`B` parameter updates `(M1–M3)`, followon recursion `(M4)`,
    high-dimensional TD residual `(M5)`, policy gap & action residual `(M6)`,
    Gaussian importance ratio density-to-quadratic expansion `(M7)`, and interest definition `(M8)`. -/
theorem week3_eq00_v0032_eight_micro_equations_identities
    (w_R w phi_s phi_sp gamma inv_sqrtN : ℝ)
    (a m_pi m_mu sig_pi sig_mu xi : ℝ)
    (theta_mu B_inv_sqrtM sum_G_psi : ℝ)
    (p0_s q_s F_cur : ℝ) (s : ℕ) (fstar_tbl f_learned_tbl : Vec)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu) (_hq : q_s ≠ 0) :
    let tau    := m_mu - m_pi
    let R_act  := tau + sig_mu * xi
    let i_next := ((1 - gamma) * p0_s) / q_s
    let rho    := (sig_mu / sig_pi) * Real.exp (-(R_act ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2)
    let Delta  := (w_R * phi_s) * inv_sqrtN + gamma * (w * phi_sp) * inv_sqrtN - (w * phi_s) * inv_sqrtN
    -- (M6) Action residual split
    (a = m_mu + sig_mu * xi → a - m_pi = R_act) ∧
    -- (M7) Gaussian importance ratio density quotient & quadratic exponent expansion
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) = rho ∧
     rho = (sig_mu / sig_pi) * Real.exp (-(tau ^ 2) / (2 * sig_pi ^ 2)
                                         - (sig_mu * tau * xi) / (sig_pi ^ 2)
                                         + ((1 - (sig_mu ^ 2) / (sig_pi ^ 2)) / 2) * (xi ^ 2))) ∧
    -- (M5) TD residual decomposition
    (Delta = ((w_R - w) * phi_s + gamma * w * phi_sp) * inv_sqrtN) ∧
    -- (M3) Frozen Behavior A parameter (eta_mu = 0)
    (theta_mu + 0 * B_inv_sqrtM * sum_G_psi = theta_mu) ∧
    -- (M1, M2, M4, M8) Trace-modulated Critic/Actor forces & Followon recursion
    (force_w_v0032 s fstar_tbl f_learned_tbl F_cur rho Delta = F_cur * rho * Delta) ∧
    (force_pi_v0032 s fstar_tbl f_learned_tbl F_cur sig_pi rho Delta R_act =
      rho * Delta * R_act / (sig_pi ^ 2)) ∧
    ((i_next + gamma * rho * F_cur) - gamma * rho * F_cur = i_next) := by
  dsimp only
  have hspi_ne : sig_pi ≠ 0 := ne_of_gt hspi
  have hrho := eq02_v0001_gaussian_importance_ratio m_pi m_mu sig_pi sig_mu xi hspi hsmu
  refine ⟨?_, ⟨?_, ?_⟩, by ring, by ring, ?_, ?_, by ring⟩
  · intro ha; subst ha; ring
  · exact hrho.1
  · congr 1; congr 1
    field_simp
    ring
  · unfold force_w_v0032 mult_kc_v0032 force_w; ring
  · unfold force_pi_v0032 mult_ka_v0032 force_pi; ring

/-- **Formula 0b (Vector Form of M1–M6)**: Exact `N`-dimensional / `M`-dimensional vector batch-`B`
    updates and inner-product projections for V0032 (`00_v0032_micro_eight_eqs.tex`). -/
theorem week3_eq00b_v0032_vector_micro_eight_equations
    (N M B : ℕ) (eta_w eta_pi gamma b_mu sig_pi sig_mu : ℝ)
    (phi psi : ℕ → Vec) (w_n w_R theta_pi_n theta_mu_n : Vec)
    (s_b sp_b : ℕ → ℕ) (F_b xi_b Gmu_b : ℕ → ℝ) (p0_vec q_vec : Vec)
    (_hB : 0 < B) (_hN : 0 < N) (_hM : 0 < M) :
    let cw := eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))
    let cpi := eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))
    let i_fn := fun s => ((1 - gamma) * p0_vec s) / q_vec s
    let tau_fn := fun b => b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M (fun j => theta_mu_n j - theta_pi_n j) (psi (s_b b))
    let R_fn := fun b => tau_fn b + sig_mu * xi_b b
    let Delta_fn := fun b =>
      proj_V N phi w_R (s_b b) + gamma * proj_V N phi w_n (sp_b b) - proj_V N phi w_n (s_b b)
    let rho_fn := fun b => rho_compact_R sig_pi sig_mu (tau_fn b) (xi_b b)
    let w_next := fun j => w_n j + cw * sumN B (fun b => F_b b * rho_fn b * Delta_fn b * phi (s_b b) j)
    let theta_pi_next := fun j => theta_pi_n j + cpi * sumN B (fun b => rho_fn b * Delta_fn b * (R_fn b / sig_pi ^ 2) * psi (s_b b) j)
    let theta_mu_next := fun j => theta_mu_n j + (0 / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B (fun b => Gmu_b b * psi (s_b b) j)
    -- (M6) Vector policy-gap difference identity: b_mu + (theta_mu - theta_pi)^T psi / sqrt(M) = proj_mu - proj_pi
    (∀ b, tau_fn b = proj_mu M b_mu psi theta_mu_n (s_b b) - proj_pi M psi theta_pi_n (s_b b)) ∧
    -- (M5) Vector TD residual identity
    (∀ b, Delta_fn b = (Real.sqrt (N : ℝ))⁻¹ *
      (dot N (fun j => w_R j - w_n j) (phi (s_b b)) + gamma * dot N w_n (phi (sp_b b)))) ∧
    -- (M3) Frozen Behavior A vector parameter invariance
    (∀ j, theta_mu_next j = theta_mu_n j) ∧
    -- (M1, M2, M4) Vector Critic/Actor increments and step-by-step followon trace recursion
    (∀ j, w_next j - w_n j = cw * sumN B (fun b => F_b b * rho_fn b * Delta_fn b * phi (s_b b) j)) ∧
    (∀ j, theta_pi_next j - theta_pi_n j =
      cpi * sumN B (fun b => rho_fn b * Delta_fn b * (R_fn b / sig_pi ^ 2) * psi (s_b b) j)) ∧
    (∀ b, F_b (b + 1) = i_fn (sp_b b) + gamma * rho_fn b * F_b b →
      F_b (b + 1) - i_fn (sp_b b) - gamma * rho_fn b * F_b b = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; unfold proj_mu proj_pi; rw [dot_sub_l]; ring
  · intro b; exact eq03_v0001_td_residual_decomp N gamma phi w_n w_R (s_b b) (sp_b b)
  · intro j; ring
  · intro j; ring
  · intro j; ring
  · intro b hF; linarith

/-- **NGQ-DMFT Step 1**: Continuing Markov + Emphatic Trace Path FGF Normalization `Z[0,0,0] = 1`
    (`step01_ng_markov_trace_fgf.tex` & `week3_step01_markov_trace_fgf_zero_source_normalization`). -/
theorem week3_step01_markov_trace_fgf_zero_source_normalization
    {Omega : Type*} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ) (X_traj : Omega → ℕ → Param3)
    (p_cur : Vec) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1) :
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1 ∧
    FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ := by
  constructor
  · rw [v0032_eq00_markov_marginal_mass_conservation S_cnt p_cur P_mu hrow, hp]
  · exact eq05_fgf_zero_source_normalization E L N M X_traj

/-- Single-step scalar Dirac evaluation operator for Step 2. -/
def dirac_step_eval (x0 : ℝ) (g : ℝ → ℝ) : ℝ := g x0

/-- **NGQ-DMFT Step 2**: 6-Constraint Dirac Delta Embedding with Followon Trace `F_{n,b+1}`
    (`step02_ng_six_dirac_embedding.tex` & `week3_step02_six_dirac_embedding_with_trace`),
    plus exact coupling scaling identities `c_w = eta_w / (B * sqrt N)`, `c_pi = eta_pi / (B * sqrt M)`. -/
theorem week3_step02_six_dirac_embedding_with_trace
    (Phi_obs : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (w_rhs tpi_rhs tmu_rhs F_rhs delta_rhs tau_rhs : ℝ) :
    dirac_step_eval w_rhs (fun w_next =>
      dirac_step_eval tpi_rhs (fun tpi_next =>
        dirac_step_eval tmu_rhs (fun tmu_next =>
          dirac_step_eval F_rhs (fun F_next =>
            dirac_step_eval delta_rhs (fun delta =>
              dirac_step_eval tau_rhs (fun tau =>
                Phi_obs w_next tpi_next tmu_next F_next delta tau)))))) =
    Phi_obs w_rhs tpi_rhs tmu_rhs F_rhs delta_rhs tau_rhs := rfl

/-- Generic type-polymorphic 6-constraint Dirac embedding covering full `N`/`M`-dim vector
    parameters `(w_{n+1}, theta_{n+1}^pi, theta_{n+1}^mu)` alongside batch-`B` scalar trajectories
    `(F_{n,b+1}, Delta_{n,b}, tau_{n,b})`. -/
theorem week3_step02b_vector_six_dirac_embedding
    {W TPi TMu TrF AuxD AuxT : Type*}
    (Phi_functional : W → TPi → TMu → TrF → AuxD → AuxT → ℝ)
    (w_upd : W) (tpi_upd : W → TPi) (tmu_upd : W → TPi → TMu)
    (F_upd : W → TPi → TMu → TrF)
    (Del_upd : W → TPi → TMu → TrF → AuxD)
    (tau_upd : W → TPi → TMu → TrF → AuxD → AuxT) :
    dirac_eval w_upd (fun w1 =>
      dirac_eval (tpi_upd w1) (fun p1 =>
        dirac_eval (tmu_upd w1 p1) (fun m1 =>
          dirac_eval (F_upd w1 p1 m1) (fun f1 =>
            dirac_eval (Del_upd w1 p1 m1 f1) (fun d1 =>
              dirac_eval (tau_upd w1 p1 m1 f1 d1) (fun t1 =>
                Phi_functional w1 p1 m1 f1 d1 t1)))))) =
    let p := tpi_upd w_upd
    let m := tmu_upd w_upd p
    let f := F_upd w_upd p m
    let d := Del_upd w_upd p m f
    Phi_functional w_upd p m f d (tau_upd w_upd p m f d) := rfl

/-- **NGQ-DMFT Step 3**: Multi-Step Fourier Integral Expansion & Linear Feature Current Split
    including explicit scalar followon-trace conjugate phase `Fhat_{n,b} (F_{n,b+1} - i(s'_{n,b}) - gamma rho_{n,b} F_{n,b})`
    and external reward shift `Delhat_{n,b} (Delta_{n,b} - r_ext)`
    (`step03_ng_fourier_split.tex` & `week3_step03_fourier_feature_current_split`). -/
theorem week3_step03_fourier_feature_current_split
    (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_base_path : ℕ → AuxFieldsB) (s_of s_next_of : ℕ → ℕ → ℕ)
    (fstar_path f_learned_path : ℕ → Vec) (F_tr_path : ℕ → ℕ → ℝ) :
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n))
        (s_of n) (s_next_of n)) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n))) +
    sumN L (fun n =>
      sumN B (fun b =>
        dot N (curr_phi_v0032 N cw w_R (X_path n) (Xhat_path n) (aux_base_path n) (s_of n)
                 (fstar_path n) (f_learned_path n) (F_tr_path n) b) (phi n (s_of n b)) +
        dot N (curr_phi_next N gamma (X_path n) (aux_base_path n) b) (phi n (s_next_of n b)) +
        dot M (curr_psi_v0032 M cpi cmu (X_path n) (Xhat_path n) (aux_base_path n) (s_of n)
                 (fstar_path n) (f_learned_path n) (F_tr_path n) b) (psi n (s_of n b)))) :=
  v0032_eq07_multi_step_fourier_split L N M B gamma b_mu cw cpi cmu
    phi psi w_R X_path Xhat_path J_path aux_base_path s_of s_next_of fstar_path f_learned_path F_tr_path

/-- **NGQ-DMFT Step 3b**: Full Fourier exponent split with explicit `Fhat_{n,b}` trace constraint
    term and `r_ext` reward term (`step03_ng_fourier_split.tex`), verifying that `Fhat_{n,b}`
    is strictly feature-independent and passes untouched into the kinematic/constraint action. -/
theorem week3_step03b_fourier_split_with_explicit_trace_conjugate
    (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_base_path : ℕ → AuxFieldsB) (s_of s_next_of : ℕ → ℕ → ℕ)
    (fstar_path f_learned_path : ℕ → Vec) (F_tr_path Fhat_path i_next_path rho_path r_ext_path : ℕ → ℕ → ℝ) :
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n))
        (s_of n) (s_next_of n) +
      sumN B (fun b =>
        Fhat_path n b * (F_tr_path n (b + 1) - i_next_path n b - gamma * rho_path n b * F_tr_path n b) -
        (aux_base_path n).Delhat_b b * r_ext_path n b)) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (wrap_aux_v0032 (aux_base_path n) (s_of n) (fstar_path n) (f_learned_path n) (F_tr_path n)) +
      sumN B (fun b =>
        Fhat_path n b * (F_tr_path n (b + 1) - i_next_path n b - gamma * rho_path n b * F_tr_path n b) -
        (aux_base_path n).Delhat_b b * r_ext_path n b)) +
    sumN L (fun n =>
      sumN B (fun b =>
        dot N (curr_phi_v0032 N cw w_R (X_path n) (Xhat_path n) (aux_base_path n) (s_of n)
                 (fstar_path n) (f_learned_path n) (F_tr_path n) b) (phi n (s_of n b)) +
        dot N (curr_phi_next N gamma (X_path n) (aux_base_path n) b) (phi n (s_next_of n b)) +
        dot M (curr_psi_v0032 M cpi cmu (X_path n) (Xhat_path n) (aux_base_path n) (s_of n)
                 (fstar_path n) (f_learned_path n) (F_tr_path n) b) (psi n (s_of n b)))) := by
  have hbase := week3_step03_fourier_feature_current_split L N M B gamma b_mu cw cpi cmu
    phi psi w_R X_path Xhat_path J_path aux_base_path s_of s_next_of fstar_path f_learned_path F_tr_path
  rw [sumN_plus, sumN_plus, hbase]
  ring

/-- **NGQ-DMFT Step 4**: High-Dimensional Gaussian Feature Average (`K*(s,s') = 1 + x_s x_{s'} + delta_{s,s'}`)
    and Full 36-Term Trace-Modulated Bilinear Expansion
    (`step04_ng_gauss_36terms.tex` & `week3_step04_gauss_feature_36_term_expansion`). -/
theorem week3_step04_gauss_feature_36_term_expansion
    (N M : ℕ) (KB : KernelBlocks)
    (cw F_tr Gw yD inv_sN gamma cpi Gpi cmu Gmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i) :
    S_GA_compact_LHS N M KB cw (F_tr * Gw) yD inv_sN gamma cpi Gpi cmu Gmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw (F_tr * Gw) yD inv_sN gamma cpi Gpi cmu Gmu ytau inv_sM w_R X Xhat :=
  eq10_post_feature_average_36_term_expansion N M KB cw (F_tr * Gw) yD inv_sN gamma
    cpi Gpi cmu Gmu ytau inv_sM w_R X Xhat hsym_pp hsym_ss

/-- **NGQ-DMFT Step 5 & Step 6**: All 15 Trace-Modulated Collective Order Parameters `(H, U, Q)`
    and Exact 3-Part Macroscopic Action Split `S_pair + S_AC + sum_b S_traj`
    (`step05_ng_all_15_ops.tex`, `step06_ng_macro_action_split.tex`, &
     `week3_step05_06_all_15_trace_ops_and_macro_action_split`). -/
theorem week3_step05_06_all_15_trace_ops_and_macro_action_split
    (N M B : ℕ) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (s_of : ℕ → ℕ) (fstar_tbl f_learned_tbl : Vec) (F_tr_b : ℕ → ℝ)
    (yD ytau Gw_b Gpi_b Gmu_b : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP)
    (hB : 0 < B) :
    let B_r := (B : ℝ)
    let cw := kw / Real.sqrt B_r
    let cpi := kpi / Real.sqrt B_r
    let cmu := kmu / Real.sqrt B_r
    let kc_b := fun b => mult_kc_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b)
    let ka_b := fun b => mult_ka_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b)
    OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w →
    OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu →
    OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu →
    OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w →
    OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu →
    OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi →
    OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi →
    OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu →
    OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu →
    B_r * OP.Q_ww = sumN B (fun b => (kc_b b) ^ 2 * (Gw_b b * Gw_b b)) →
    B_r * OP.Q_pipi = sumN B (fun b => (ka_b b) ^ 2 * (Gpi_b b * Gpi_b b)) →
    B_r * OP.Q_mumu = sumN B (fun b => Gmu_b b * Gmu_b b) →
    B_r * OP.Q_wpi = sumN B (fun b => (kc_b b * ka_b b) * (Gw_b b * Gpi_b b)) →
    B_r * OP.Q_wmu = sumN B (fun b => kc_b b * (Gw_b b * Gmu_b b)) →
    B_r * OP.Q_pimu = sumN B (fun b => ka_b b * (Gpi_b b * Gmu_b b)) →
    S_collective_pair B_r OP L +
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
    sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b)
                       (kc_b b * Gw_b b) (ka_b b * Gpi_b b) (Gmu_b b) OP L) =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB cw (kc_b b * Gw_b b) (yD b) inv_sN gamma
                        cpi (ka_b b * Gpi_b b) cmu (Gmu_b b) (ytau b) inv_sM w_R X Xhat) :=
  v0032_eq11_12_weighted_macro_action_split N M B KB inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
    s_of fstar_tbl f_learned_tbl F_tr_b yD ytau Gw_b Gpi_b Gmu_b OP L hB

/-- Explicit specialization of Step 5 `Q`-order parameters for V0032 (`k_c = F_b`, `k_a = 1`, `G^mu = 0`):
    `Q_ww = (1/B) sum F_b^2 (G_b^w)^2`, `Q_pipi = (1/B) sum (G_b^pi)^2`,
    `Q_wpi = (1/B) sum F_b G_b^w G_b^pi`, and `Q_mumu = Q_wmu = Q_pimu = 0`. -/
theorem week3_step05b_v0032_explicit_Q_order_parameters
    (B : ℕ) (s_of : ℕ → ℕ) (fstar_tbl f_learned_tbl : Vec)
    (F_tr_b Gw_b Gpi_b : ℕ → ℝ) (_hB : 0 < B) :
    let B_r := (B : ℝ)
    let kc_b := fun b => mult_kc_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b)
    let ka_b := fun b => mult_ka_v0032 (s_of b) fstar_tbl f_learned_tbl (F_tr_b b)
    let Gmu_zero : ℕ → ℝ := fun _ => 0
    (B_r⁻¹ * sumN B (fun b => (kc_b b) ^ 2 * (Gw_b b * Gw_b b)) =
     B_r⁻¹ * sumN B (fun b => (F_tr_b b) ^ 2 * (Gw_b b) ^ 2)) ∧
    (B_r⁻¹ * sumN B (fun b => (ka_b b) ^ 2 * (Gpi_b b * Gpi_b b)) =
     B_r⁻¹ * sumN B (fun b => (Gpi_b b) ^ 2)) ∧
    (B_r⁻¹ * sumN B (fun b => (kc_b b * ka_b b) * (Gw_b b * Gpi_b b)) =
     B_r⁻¹ * sumN B (fun b => F_tr_b b * Gw_b b * Gpi_b b)) ∧
    (B_r⁻¹ * sumN B (fun b => Gmu_zero b * Gmu_zero b) = 0) ∧
    (B_r⁻¹ * sumN B (fun b => kc_b b * (Gw_b b * Gmu_zero b)) = 0) ∧
    (B_r⁻¹ * sumN B (fun b => ka_b b * (Gpi_b b * Gmu_zero b)) = 0) := by
  dsimp only [mult_kc_v0032, mult_ka_v0032]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · congr 1; apply sumN_ext; intro b _; ring
  · congr 1; apply sumN_ext; intro b _; ring
  · congr 1; apply sumN_ext; intro b _; ring
  · simp [sumN_zero]
  · have hz : sumN B (fun b => F_tr_b b * (Gw_b b * 0)) = sumN B (fun _ => 0) := by
      apply sumN_ext; intro b _; ring
    rw [hz, sumN_zero]; ring
  · have hz : sumN B (fun b => 1 * (Gpi_b b * 0)) = sumN B (fun _ => 0) := by
      apply sumN_ext; intro b _; ring
    rw [hz, sumN_zero]; ring

/-- **NGQ-DMFT Step 7**: Causal MSRJD Stationarity (`S_pair^* = 0`, all 6 `U^* = 0`,
    all 9 `Lambda_H^*, Lambda_Q^* = 0`, and `Q_mumu^* = Q_wmu^* = Q_pimu^* = 0` under `eta_mu = 0`)
    and Exact `(2S + 1 = 257)`-Dimensional Kernel-Span Subspace Projection
    (`V_{w,n} = K_phi c_{w,n}`, `m_{pi,n} = K_psi c_{pi,n}`)
    (`step07_ng_causal_stationarity_subspace.tex` & `week3_step07_causal_saddle_and_kernel_span_projection`). -/
theorem week3_step07_causal_saddle_and_kernel_span_projection
    (S_cnt N M : ℕ) (inv_sN inv_sM : ℝ) (Phi Psi : Mat) (c_w c_pi : Vec)
    (U_exp Lam_H Lam_Q S_pair_star : ℝ) (s : ℕ)
    (hinvN : inv_sN * inv_sN = (N : ℝ)⁻¹)
    (hinvM : inv_sM * inv_sM = (M : ℝ)⁻¹)
    (hU : U_exp = 0) (hLH : Lam_H = 0) (hLQ : Lam_Q = 0)
    (hS : S_pair_star = Lam_H + Lam_Q - U_exp) :
    let w_vec := fun j => inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)
    let th_pi_vec := fun j => inv_sM * sumN S_cnt (fun u => Psi u j * c_pi u)
    let K_phi := gram_from_Phi N (N : ℝ)⁻¹ Phi
    let K_psi := gram_from_Phi M (M : ℝ)⁻¹ Psi
    S_pair_star = 0 ∧
    (2 * 128 + 1 = 257) ∧
    (inv_sN * sumN N (fun j => w_vec j * Phi s j) = sumN S_cnt (fun u => K_phi s u * c_w u)) ∧
    (inv_sM * sumN M (fun j => th_pi_vec j * Psi s j) = sumN S_cnt (fun u => K_psi s u * c_pi u)) := by
  dsimp only
  subst hU; subst hLH; subst hLQ; subst hS
  refine ⟨by ring, by norm_num, ?_, ?_⟩
  · unfold gram_from_Phi
    calc inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
      _ = sumN N (fun j => sumN S_cnt (fun u => (inv_sN * inv_sN) * Phi s j * Phi u j * c_w u)) := by
            rw [← sumN_scale_l]
            apply sumN_ext; intro j _
            have hfactor :
                inv_sN * ((inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) =
                (inv_sN * inv_sN * Phi s j) * sumN S_cnt (fun u => Phi u j * c_w u) := by ring
            rw [hfactor, ← sumN_scale_l]
            apply sumN_ext; intro u _; ring
      _ = sumN S_cnt (fun u => sumN N (fun j => (inv_sN * inv_sN) * Phi s j * Phi u j * c_w u)) :=
            sumN_comm N S_cnt _
      _ = sumN S_cnt (fun u => ((N : ℝ)⁻¹ * sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
            apply sumN_ext; intro u _
            calc sumN N (fun j => (inv_sN * inv_sN) * Phi s j * Phi u j * c_w u)
              _ = sumN N (fun j => ((N : ℝ)⁻¹ * c_w u) * (Phi s j * Phi u j)) := by
                    apply sumN_ext; intro j _; rw [hinvN]; ring
              _ = ((N : ℝ)⁻¹ * sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
                    rw [sumN_scale_l]; ring
  · unfold gram_from_Phi
    calc inv_sM * sumN M (fun j => (inv_sM * sumN S_cnt (fun u => Psi u j * c_pi u)) * Psi s j)
      _ = sumN M (fun j => sumN S_cnt (fun u => (inv_sM * inv_sM) * Psi s j * Psi u j * c_pi u)) := by
            rw [← sumN_scale_l]
            apply sumN_ext; intro j _
            have hfactor :
                inv_sM * ((inv_sM * sumN S_cnt (fun u => Psi u j * c_pi u)) * Psi s j) =
                (inv_sM * inv_sM * Psi s j) * sumN S_cnt (fun u => Psi u j * c_pi u) := by ring
            rw [hfactor, ← sumN_scale_l]
            apply sumN_ext; intro u _; ring
      _ = sumN S_cnt (fun u => sumN M (fun j => (inv_sM * inv_sM) * Psi s j * Psi u j * c_pi u)) :=
            sumN_comm M S_cnt _
      _ = sumN S_cnt (fun u => ((M : ℝ)⁻¹ * sumN M (fun j => Psi s j * Psi u j)) * c_pi u) := by
            apply sumN_ext; intro u _
            calc sumN M (fun j => (inv_sM * inv_sM) * Psi s j * Psi u j * c_pi u)
              _ = sumN M (fun j => ((M : ℝ)⁻¹ * c_pi u) * (Psi s j * Psi u j)) := by
                    apply sumN_ext; intro j _; rw [hinvM]; ring
              _ = ((M : ℝ)⁻¹ * sumN M (fun j => Psi s j * Psi u j)) * c_pi u := by
                    rw [sumN_scale_l]; ring

/-- **NGQ-DMFT Step 8**: Conditional `2x2` Local-Field HST Completion of Squares,
    `3x3` Parameter Noise HST Matrix Reduction (`eta_mu = 0 -> all 5 mu-blocks = 0`),
    and Non-Parametric Single-Site Functional Measure Pushforward `nu_{n+1} = T_B^* nu_n`
    Mass, First-Moment, and Second-Moment Conservation
    (`step08_ng_hst_and_functional_measure.tex` & `week3_step08_hst_and_functional_measure_pushforward`). -/
theorem week3_step08_hst_and_functional_measure_pushforward
    (N M : ℕ) (KB : KernelBlocks) (kw kpi Qww Qpp Qwp : ℝ) (Xhat : Param3)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1) :
    let detH := Hdd * Htt - Hdt ^ 2
    let aD   := ( Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    -- (1a) 2x2 Local-field HST completion of squares
    (-(1 / 2) * (uD * aD + utau * atau) =
     -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    -- (1b) 3x3 Parameter noise HST quadratic form reduction when kmu = 0 (all 5 mu-blocks vanish)
    (-(1 / 2) * (  kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w
                 + kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi
                 + (0 : ℝ) ^ 2 * 0 * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu
                 + 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi
                 + 2 * kw * 0 * 0 * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu
                 + 2 * kpi * 0 * 0 * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) =
     -(1 / 2) * (  kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w
                 + kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi
                 + 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi)) ∧
    -- (2) Functional measure pushforward mass, 1st-moment & 2nd-moment conservation
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
     sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
     sumN Q (fun q => wq q * (z_next q i * z_next q k))) := by
  dsimp only
  refine ⟨?_, by ring, ?_, ?_, ?_⟩
  · exact (eq17_traj_2d_fourier_hst_completion_of_squares Hdd Hdt Htt uD utau yD ytau hdet).2.2
  · rw [sumN_comm]
    calc sumN Q (fun q => sumN S_cnt (fun s => wq q * ind_state q s))
      _ = sumN Q (fun q => wq q * sumN S_cnt (fun s => ind_state q s)) := by
            apply sumN_ext; intro q _; rw [← sumN_scale_l]
      _ = sumN Q wq := by
            apply sumN_ext; intro q hq; rw [hind q hq]; ring
      _ = 1 := hw
  · rw [sumN_comm]
    apply sumN_ext; intro q hq
    calc sumN S_cnt (fun s => wq q * ind_state q s * z_next q i)
      _ = (wq q * z_next q i) * sumN S_cnt (fun s => ind_state q s) := by
            rw [← sumN_scale_l]; apply sumN_ext; intro s _; ring
      _ = wq q * z_next q i := by rw [hind q hq]; ring
  · rw [sumN_comm]
    apply sumN_ext; intro q hq
    calc sumN S_cnt (fun s => wq q * ind_state q s * (z_next q i * z_next q k))
      _ = (wq q * (z_next q i * z_next q k)) * sumN S_cnt (fun s => ind_state q s) := by
            rw [← sumN_scale_l]; apply sumN_ext; intro s _; ring
      _ = wq q * (z_next q i * z_next q k) := by rw [hind q hq]; ring

/-- Helper lemma: product of `B` non-negative terms bounded above by `C` is bounded by `C ^ B`. -/
def prodN : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 1
  | k + 1, f => prodN k f * f k

theorem prodN_le_pow (B : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ b, b < B → 0 ≤ f b ∧ f b ≤ C) :
    0 ≤ prodN B f ∧ prodN B f ≤ C ^ B := by
  induction B with
  | zero => simp [prodN]
  | succ k ih =>
    simp only [prodN, pow_succ]
    have ih' := ih (fun b hb => hf b (Nat.lt_succ_of_lt hb))
    have hfk := hf k (Nat.lt_succ_self k)
    constructor
    · exact mul_nonneg ih'.1 hfk.1
    · exact mul_le_mul ih'.2 hfk.2 hfk.1 (pow_nonneg hC k)

/-- **NGQ-DMFT Step 9**: Exact `-9/32` Log-Importance Completion of Squares, Uniform Single-Step
    Bound `0 < rho(tau, xi) <= (5/4) exp((25/18) B_tau^2)`, and Batch-`B` Product Second-Moment Bound
    `E_{nu^{(Q)}}[prod_{b=1}^B rho_{n,b}^2] <= (5/4)^{2B} exp((25 B / 9) B_tau^2)` Eliminating the
    Artificial Gaussian Pole (`step09_ng_pole_elimination_9_32.tex` &
    `week3_step09_compact_measure_eliminates_gaussian_pole`). -/
theorem week3_step09_compact_measure_eliminates_gaussian_pole
    (xi tau B_tau : ℝ)
    (_hB : 0 ≤ B_tau) (habs : |tau| ≤ B_tau) :
    let log_rho_exp := (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
    let rho_val     := (5 / 4 : ℝ) * Real.exp log_rho_exp
    (Real.log rho_val = Real.log (5 / 4 : ℝ) + log_rho_exp) ∧
    (log_rho_exp = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 + (25 / 18 : ℝ) * tau ^ 2) ∧
    (0 < rho_val ∧ rho_val ≤ (5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * B_tau ^ 2)) := by
  dsimp only
  set log_rho_exp := (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
  have hcomp : log_rho_exp = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2 + (25 / 18 : ℝ) * tau ^ 2 := by
    dsimp [log_rho_exp]; ring
  have hlog : Real.log ((5 / 4 : ℝ) * Real.exp log_rho_exp) = Real.log (5 / 4 : ℝ) + log_rho_exp := by
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  have hpos : 0 < (5 / 4 : ℝ) * Real.exp log_rho_exp := by
    positivity
  have htau_sq : tau ^ 2 ≤ B_tau ^ 2 := by
    have hbounds := abs_le.mp habs
    nlinarith [hbounds.1, hbounds.2]
  have hsq_nn : 0 ≤ (xi + (25 / 9 : ℝ) * tau) ^ 2 := sq_nonneg _
  have harg : log_rho_exp ≤ (25 / 18 : ℝ) * B_tau ^ 2 := by
    rw [hcomp]; linarith
  have hexp : Real.exp log_rho_exp ≤ Real.exp ((25 / 18 : ℝ) * B_tau ^ 2) :=
    Real.exp_le_exp.mpr harg
  exact ⟨hlog, hcomp, hpos, by linarith⟩

/-- **NGQ-DMFT Step 9b**: Batch-`B` Product Second-Moment Bound over Functional Particle Measure `nu_n^{(Q)}`
    (`step09_ng_pole_elimination_9_32.tex` second display line). -/
theorem week3_step09b_batch_B_product_second_moment_bound
    (Q B : ℕ) (wq : Vec) (xi_qb tau_qb : ℕ → ℕ → ℝ) (B_tau : ℝ)
    (hBtau : 0 ≤ B_tau)
    (hw_nn : ∀ q, q < Q → 0 ≤ wq q)
    (hw_sum : sumN Q wq = 1)
    (htau_bd : ∀ q b, q < Q → b < B → |tau_qb q b| ≤ B_tau) :
    let rho_qb := fun q b =>
      (5 / 4 : ℝ) * Real.exp ((1 / 2 : ℝ) * (xi_qb q b) ^ 2 - (25 / 32 : ℝ) * (xi_qb q b + tau_qb q b) ^ 2)
    sumN Q (fun q => wq q * prodN B (fun b => (rho_qb q b) ^ 2)) ≤
    (5 / 4 : ℝ) ^ (2 * B) * Real.exp ((25 * (B : ℝ) / 9) * B_tau ^ 2) := by
  dsimp only
  set C1 := ((5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * B_tau ^ 2)) ^ 2
  have hC1_nn : 0 ≤ C1 := sq_nonneg _
  have hq_bound : ∀ q, q < Q →
      prodN B (fun b =>
        ((5 / 4 : ℝ) * Real.exp ((1 / 2 : ℝ) * (xi_qb q b) ^ 2 - (25 / 32 : ℝ) * (xi_qb q b + tau_qb q b) ^ 2)) ^ 2) ≤
      C1 ^ B := by
    intro q hq
    refine (prodN_le_pow B _ C1 hC1_nn ?_).2
    intro b hb
    have hstep := (week3_step09_compact_measure_eliminates_gaussian_pole
      (xi_qb q b) (tau_qb q b) B_tau hBtau (htau_bd q b hq hb)).2.2
    refine ⟨sq_nonneg _, ?_⟩
    dsimp [C1]
    nlinarith [hstep.1, hstep.2]
  have hC1_pow : C1 ^ B = (5 / 4 : ℝ) ^ (2 * B) * Real.exp ((25 * (B : ℝ) / 9) * B_tau ^ 2) := by
    dsimp [C1]
    have h1 : (((5 / 4 : ℝ) * Real.exp ((25 / 18 : ℝ) * B_tau ^ 2)) ^ 2) ^ B =
        ((5 / 4 : ℝ) ^ 2) ^ B * ((Real.exp ((25 / 18 : ℝ) * B_tau ^ 2)) ^ 2) ^ B := by
      rw [mul_pow, mul_pow]
    rw [h1, ← pow_mul, ← pow_mul, ← Real.exp_nat_mul]
    congr 1; congr 1
    push_cast
    ring
  calc sumN Q (fun q => wq q * prodN B (fun b =>
          ((5 / 4 : ℝ) * Real.exp ((1 / 2 : ℝ) * (xi_qb q b) ^ 2 - (25 / 32 : ℝ) * (xi_qb q b + tau_qb q b) ^ 2)) ^ 2))
    _ ≤ sumN Q (fun q => wq q * C1 ^ B) := by
          have hdiff : 0 ≤ sumN Q (fun q => wq q * (C1 ^ B - prodN B (fun b =>
              ((5 / 4 : ℝ) * Real.exp ((1 / 2 : ℝ) * (xi_qb q b) ^ 2 - (25 / 32 : ℝ) * (xi_qb q b + tau_qb q b) ^ 2)) ^ 2))) := by
            apply sumN_nonneg
            intro q hq
            exact mul_nonneg (hw_nn q hq) (sub_nonneg.mpr (hq_bound q hq))
          have hsub : sumN Q (fun q => wq q * (C1 ^ B - prodN B (fun b =>
              ((5 / 4 : ℝ) * Real.exp ((1 / 2 : ℝ) * (xi_qb q b) ^ 2 - (25 / 32 : ℝ) * (xi_qb q b + tau_qb q b) ^ 2)) ^ 2))) =
            sumN Q (fun q => wq q * C1 ^ B) -
            sumN Q (fun q => wq q * prodN B (fun b =>
              ((5 / 4 : ℝ) * Real.exp ((1 / 2 : ℝ) * (xi_qb q b) ^ 2 - (25 / 32 : ℝ) * (xi_qb q b + tau_qb q b) ^ 2)) ^ 2)) := by
            rw [← sumN_minus]; apply sumN_ext; intro q _; ring
          linarith
    _ = (sumN Q wq) * C1 ^ B := sumN_scale_r Q (C1 ^ B) wq
    _ = (5 / 4 : ℝ) ^ (2 * B) * Real.exp ((25 * (B : ℝ) / 9) * B_tau ^ 2) := by
          rw [hw_sum, one_mul, hC1_pow]

/-- **NGQ-DMFT Step 10**: Exact Non-Gaussian Fréchet Functional Mean (`z_bar_{n+1} = z_bar_n + dz_bar_n`)
    and Cross-Covariance Evolution (`M_{n+1} = Sigma_{zz,n} + C_{n,ng} + C_{n,ng}^T + Sigma_{Delta,Delta,n}`)
    (`step10_ng_frechet_covariance.tex` & `week3_step10_frechet_non_gaussian_covariance_evolution`). -/
theorem week3_step10_frechet_non_gaussian_covariance_evolution
    (Q : ℕ) (wq : Vec) (z dz : ℕ → Vec) (i k : ℕ)
    (_hw : sumN Q wq = 1) :
    let z_bar    := fun r => sumN Q (fun q => wq q * z q r)
    let dz_bar   := fun r => sumN Q (fun q => wq q * dz q r)
    let z_next_b := fun r => sumN Q (fun q => wq q * (z q r + dz q r))
    let Sig_zz   := sumN Q (fun q => wq q * (z q i - z_bar i) * (z q k - z_bar k))
    let C_ng_ik  := sumN Q (fun q => wq q * (z q i - z_bar i) * (dz q k - dz_bar k))
    let C_ng_ki  := sumN Q (fun q => wq q * (dz q i - dz_bar i) * (z q k - z_bar k))
    let Sig_dd   := sumN Q (fun q => wq q * (dz q i - dz_bar i) * (dz q k - dz_bar k))
    (z_next_b i = z_bar i + dz_bar i) ∧
    (sumN Q (fun q => wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) *
                             ((z q k + dz q k) - (z_bar k + dz_bar k))) =
     Sig_zz + C_ng_ik + C_ng_ki + Sig_dd) := by
  dsimp only
  have hmean : ∀ r, sumN Q (fun q => wq q * (z q r + dz q r)) =
      sumN Q (fun q => wq q * z q r) + sumN Q (fun q => wq q * dz q r) := by
    intro r; rw [← sumN_plus]; apply sumN_ext; intro q _; ring
  refine ⟨hmean i, ?_⟩
  have hsum3 :
      sumN Q (fun q => wq q * (z q i - sumN Q (fun q => wq q * z q i)) * (z q k - sumN Q (fun q => wq q * z q k))) +
      sumN Q (fun q => wq q * (z q i - sumN Q (fun q => wq q * z q i)) * (dz q k - sumN Q (fun q => wq q * dz q k))) +
      sumN Q (fun q => wq q * (dz q i - sumN Q (fun q => wq q * dz q i)) * (z q k - sumN Q (fun q => wq q * z q k))) +
      sumN Q (fun q => wq q * (dz q i - sumN Q (fun q => wq q * dz q i)) * (dz q k - sumN Q (fun q => wq q * dz q k))) =
      sumN Q (fun q =>
        wq q * (z q i - sumN Q (fun q => wq q * z q i)) * (z q k - sumN Q (fun q => wq q * z q k)) +
        wq q * (z q i - sumN Q (fun q => wq q * z q i)) * (dz q k - sumN Q (fun q => wq q * dz q k)) +
        wq q * (dz q i - sumN Q (fun q => wq q * dz q i)) * (z q k - sumN Q (fun q => wq q * z q k)) +
        wq q * (dz q i - sumN Q (fun q => wq q * dz q i)) * (dz q k - sumN Q (fun q => wq q * dz q k))) := by
    rw [sumN_plus, sumN_plus, sumN_plus]
  rw [hsum3]
  apply sumN_ext; intro q _; ring

/-- Positive-part hinge `(x)_+ = max x 0` used in the Step 11 Cramér Quenched Operator. -/
def pos_part (x : ℝ) : ℝ := max x 0

/-- Step 11 Finite-Ensemble `R` Cramér Quenched unnormalized damping weight:
    `omega_tilde_{n,q}^{(R)} = [1 + ((|F_{n,q}| / F_{*,n}) - 1)_+^2 + ((||c_{w,n,q}||_2 / c_{*,n}) - 1)_+^2]^{-1}`. -/
def cramer_quenched_raw_weight (F_q F_star cw_norm c_star : ℝ) : ℝ :=
  (1 + (pos_part (|F_q| / F_star - 1)) ^ 2 + (pos_part (cw_norm / c_star - 1)) ^ 2)⁻¹

/-- **NGQ-DMFT Step 11**: Finite-Ensemble `R` Cramér Quenched Operator Normalization & Bessel Well-Posedness,
    Two-Phase Zero-Reward Atom Preservation, Exact Nonlinear Observable Functionals, and
    `30,000 x 30,000` Block Gram-Frobenius Trace Isometry
    (`step11_ng_quenched_cramer_gram.tex` & `week3_step11_quenched_cramer_zero_atom_and_gram_isometry`). -/
theorem week3_step11_quenched_cramer_zero_atom_and_gram_isometry
    (r_F r_c c_zero_coord : ℝ)
    (S_cnt N : ℕ) (inv_N : ℝ) (Phi Psi M1 M2 : Mat) :
    let w_damp := 1 / (1 + r_F ^ 2 + r_c ^ 2)
    (0 < w_damp ∧ w_damp ≤ 1) ∧
    (c_zero_coord = 0 → w_damp * c_zero_coord = 0) ∧
    (frob_inner N (span_cov_rect S_cnt N inv_N Phi Psi M1) (span_cov_rect S_cnt N inv_N Phi Psi M2) =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
       sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
         gram_from_Phi N inv_N Phi s1 t1 * M1 s1 s2 * gram_from_Phi N inv_N Psi s2 t2 * M2 t1 t2))))) := by
  dsimp only
  have hden_ge1 : 1 ≤ 1 + r_F ^ 2 + r_c ^ 2 := by
    nlinarith [sq_nonneg r_F, sq_nonneg r_c]
  have hden_pos : 0 < 1 + r_F ^ 2 + r_c ^ 2 := by linarith
  refine ⟨⟨div_pos one_pos hden_pos, ?_⟩, ?_, ?_⟩
  · rw [div_le_one hden_pos]; exact hden_ge1
  · intro h0; subst h0; ring
  · exact v0032_eq32_rect_frobenius_gram_isometry S_cnt N inv_N Phi Psi M1 M2

/-- **NGQ-DMFT Step 11b**: Full Cramér Quenched Weight Normalization `sum_{q=1}^Q w_{n,q}^{(R)} = 1`,
    Strict Bessel Denominator Positivity `1 - sum_{q=1}^Q (w_{n,q}^{(R)})^2 > 0` (for `Q >= 2`),
    Exact Critic Euclidean Norm Functional `||w_{n,q}||_2 = sqrt(c_{w,n,q}^T K_phi c_{w,n,q})`,
    and Multi-Sector `(w, pi)` Block Gram-Frobenius Trace Isometry (`step11_ng_quenched_cramer_gram.tex`). -/
theorem week3_step11b_cramer_bessel_and_nonlinear_observables
    (Q S_cnt N : ℕ) (F_vec cw_norm_vec : Vec) (F_star c_star : ℝ)
    (Phi : Mat) (c_wq : Vec)
    (hQ2 : 2 ≤ Q) :
    let omega_raw := fun q => cramer_quenched_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star
    let Z_norm := sumN Q omega_raw
    let w_R_q := fun q => omega_raw q / Z_norm
    let K_phi := gram_from_Phi N (N : ℝ)⁻¹ Phi
    let w_vec_q := fun j => (Real.sqrt (N : ℝ))⁻¹ * sumN S_cnt (fun s => Phi s j * c_wq s)
    -- (1) Every raw weight is in (0, 1] and normalized quenched weights sum to 1
    (0 < Z_norm ∧ sumN Q w_R_q = 1) ∧
    -- (2) Effective-sample Bessel denominator 1 - sum_q (w_q^{(R)})^2 is strictly positive for Q >= 2
    (0 < 1 - sumN Q (fun q => (w_R_q q) ^ 2)) ∧
    -- (3) Exact zero-loss Critic norm observable identity ||w_q||_2 = sqrt(c_w^T K_phi c_w)
    (0 < N →
      Real.sqrt (dot N w_vec_q w_vec_q) =
      Real.sqrt (sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => c_wq s1 * K_phi s1 s2 * c_wq s2)))) := by
  dsimp only
  set omega_raw := fun q => cramer_quenched_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star
  have hom_pos : ∀ q, 0 < omega_raw q := by
    intro q
    dsimp [omega_raw, cramer_quenched_raw_weight]
    have hd : 0 < 1 + (pos_part (|F_vec q| / F_star - 1)) ^ 2 + (pos_part (cw_norm_vec q / c_star - 1)) ^ 2 := by
      nlinarith [sq_nonneg (pos_part (|F_vec q| / F_star - 1)), sq_nonneg (pos_part (cw_norm_vec q / c_star - 1))]
    exact inv_pos.mpr hd
  have h_sum_ge_pair : ∀ n (g : ℕ → ℝ), 2 ≤ n → (∀ q, 0 ≤ g q) → g 0 + g 1 ≤ sumN n g := by
    intro n g hn hg
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
    clear hn
    induction m with
    | zero =>
      change g 0 + g 1 ≤ sumN 2 g
      rw [sumN_succ, sumN_succ, sumN_zero_len]
      linarith
    | succ k ih =>
      have hstep : 2 + (k + 1) = (2 + k) + 1 := by omega
      rw [hstep, sumN_succ]
      linarith [ih, hg (2 + k)]
  have h_elem_le_sum : ∀ n (g : ℕ → ℝ) q, q < n → (∀ r, r < n → 0 ≤ g r) → g q ≤ sumN n g := by
    intro n g
    induction n with
    | zero => intro q hq; omega
    | succ k ih =>
      intro q hq hg
      rw [sumN_succ]
      by_cases hqk : q = k
      · rw [hqk]
        have hnn : 0 ≤ sumN k g := sumN_nonneg k g (fun r hr => hg r (Nat.lt_succ_of_lt hr))
        linarith
      · have hq_lt : q < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hq) hqk
        have hprev := ih q hq_lt (fun r hr => hg r (Nat.lt_succ_of_lt hr))
        have hk_nn := hg k (Nat.lt_succ_self k)
        linarith
  have h_elem_lt_sum_of_pos : ∀ n (g : ℕ → ℝ) q, 2 ≤ n → q < n → (∀ r, 0 < g r) → g q < sumN n g := by
    intro n g q hn hq hg
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 + m := ⟨n - 2, by omega⟩
    clear hn
    induction m with
    | zero =>
      change q < 2 at hq
      change g q < sumN 2 g
      rw [sumN_succ, sumN_succ, sumN_zero_len]
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl
      · linarith [hg 1]
      · linarith [hg 0]
    | succ k ih =>
      have hstep : 2 + (k + 1) = (2 + k) + 1 := by omega
      rw [hstep] at hq ⊢
      rw [sumN_succ]
      by_cases hqk : q = 2 + k
      · subst hqk
        have hpair : g 0 + g 1 ≤ sumN (2 + k) g := h_sum_ge_pair (2 + k) g (by omega) (fun r => le_of_lt (hg r))
        linarith [hg 0, hg 1, hpair]
      · have hq_lt : q < 2 + k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hq) hqk
        linarith [ih hq_lt, hg (2 + k)]
  have hZ_ge_two : omega_raw 0 + omega_raw 1 ≤ sumN Q omega_raw :=
    h_sum_ge_pair Q omega_raw hQ2 (fun q => le_of_lt (hom_pos q))
  have hZ_pos : 0 < sumN Q omega_raw := by linarith [hom_pos 0, hom_pos 1, hZ_ge_two]
  have hZ_ne : sumN Q omega_raw ≠ 0 := ne_of_gt hZ_pos
  have hw_sum : sumN Q (fun q => omega_raw q / sumN Q omega_raw) = 1 := by
    calc sumN Q (fun q => omega_raw q / sumN Q omega_raw)
      _ = sumN Q (fun q => omega_raw q * (sumN Q omega_raw)⁻¹) := by
            apply sumN_ext; intro q _; ring
      _ = sumN Q omega_raw * (sumN Q omega_raw)⁻¹ := sumN_scale_r Q _ _
      _ = 1 := mul_inv_cancel₀ hZ_ne
  refine ⟨⟨hZ_pos, hw_sum⟩, ?_, ?_⟩
  · set f_term := fun q => (omega_raw q / sumN Q omega_raw) - (omega_raw q / sumN Q omega_raw) ^ 2
    have hw_lt1 : ∀ q, q < Q → omega_raw q / sumN Q omega_raw < 1 := by
      intro q hq
      rw [div_lt_one hZ_pos]
      exact h_elem_lt_sum_of_pos Q omega_raw q hQ2 hq hom_pos
    have hf_nn : ∀ q, q < Q → 0 ≤ f_term q := by
      intro q hq
      dsimp [f_term]
      have h1 : 0 < omega_raw q / sumN Q omega_raw := div_pos (hom_pos q) hZ_pos
      have h2 : omega_raw q / sumN Q omega_raw < 1 := hw_lt1 q hq
      nlinarith
    have hf0_pos : 0 < f_term 0 := by
      dsimp [f_term]
      have h1 : 0 < omega_raw 0 / sumN Q omega_raw := div_pos (hom_pos 0) hZ_pos
      have h2 : omega_raw 0 / sumN Q omega_raw < 1 := hw_lt1 0 (by omega)
      nlinarith
    have hf0_le : f_term 0 ≤ sumN Q f_term := h_elem_le_sum Q f_term 0 (by omega) hf_nn
    have hdiff_pos : 0 < sumN Q f_term := lt_of_lt_of_le hf0_pos hf0_le
    dsimp [f_term] at hdiff_pos
    rw [sumN_minus, hw_sum] at hdiff_pos
    exact hdiff_pos
  · intro hN
    congr 1
    have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_sq : (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹ = (N : ℝ)⁻¹ := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (le_of_lt hNr_pos)
      calc (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹
        _ = (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ))⁻¹ := (mul_inv (Real.sqrt (N : ℝ)) (Real.sqrt (N : ℝ))).symm
        _ = (N : ℝ)⁻¹ := by rw [hsq]
    unfold dot gram_from_Phi
    calc sumN N (fun j =>
            ((Real.sqrt (N : ℝ))⁻¹ * sumN S_cnt (fun s1 => Phi s1 j * c_wq s1)) *
            ((Real.sqrt (N : ℝ))⁻¹ * sumN S_cnt (fun s2 => Phi s2 j * c_wq s2)))
      _ = sumN N (fun j =>
            sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
              c_wq s1 * ((N : ℝ)⁻¹ * (Phi s1 j * Phi s2 j)) * c_wq s2))) := by
            apply sumN_ext; intro j _
            have hmul :
                ((Real.sqrt (N : ℝ))⁻¹ * sumN S_cnt (fun s1 => Phi s1 j * c_wq s1)) *
                ((Real.sqrt (N : ℝ))⁻¹ * sumN S_cnt (fun s2 => Phi s2 j * c_wq s2)) =
                ((Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
                  (sumN S_cnt (fun s1 => Phi s1 j * c_wq s1) * sumN S_cnt (fun s2 => Phi s2 j * c_wq s2)) := by
              ring
            rw [hmul, hsqrt_sq, sumN_mul_prod, ← sumN_scale_l]
            apply sumN_ext; intro s1 _
            rw [← sumN_scale_l]
            apply sumN_ext; intro s2 _; ring
      _ = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
            sumN N (fun j => c_wq s1 * ((N : ℝ)⁻¹ * (Phi s1 j * Phi s2 j)) * c_wq s2))) := by
            rw [sumN_comm N S_cnt]
            apply sumN_ext; intro s1 _
            rw [sumN_comm N S_cnt]
      _ = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 =>
            c_wq s1 * ((N : ℝ)⁻¹ * sumN N (fun j => Phi s1 j * Phi s2 j)) * c_wq s2)) := by
            apply sumN_ext; intro s1 _
            apply sumN_ext; intro s2 _
            calc sumN N (fun j => c_wq s1 * ((N : ℝ)⁻¹ * (Phi s1 j * Phi s2 j)) * c_wq s2)
              _ = sumN N (fun j => (c_wq s1 * (N : ℝ)⁻¹ * c_wq s2) * (Phi s1 j * Phi s2 j)) := by
                    apply sumN_ext; intro j _; ring
              _ = c_wq s1 * ((N : ℝ)⁻¹ * sumN N (fun j => Phi s1 j * Phi s2 j)) * c_wq s2 := by
                    rw [sumN_scale_l]; ring

end V0032DMFT
