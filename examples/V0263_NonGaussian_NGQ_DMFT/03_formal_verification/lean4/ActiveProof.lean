import DMFTFoundations
import ActiveProof.Step01
import ActiveProof.Step02
import ActiveProof.Step03
import ActiveProof.Step04
import ActiveProof.Step05
import ActiveProof.Step06
import ActiveProof.Step07
import ActiveProof.Step08
import ActiveProof.Step09
import ActiveProof.Step10
import ActiveProof.Step11

noncomputable section
namespace V0263Cert
open DMFTFoundations

#check @V0263Cert.v0263_ngq_step01_markov_trace_fgf
#check @V0263Cert.v0263_ngq_step02_dirac_and_kesten_step
#check @V0263Cert.v0263_ngq_step03_fourier_trace_split
#check @V0263Cert.v0263_ngq_step04_trace_36_term_expansion
#check @V0263Cert.v0263_ngq_step05_trace_Q_parameters
#check @V0263Cert.v0263_ngq_step06_weighted_macro_split
#check @V0263Cert.v0263_ngq_step07_kernel_span_projection
#check @V0263Cert.v0263_ngq_step08_functional_measure_pushforward
#check @V0263Cert.v0263_ngq_step09_compact_measure_pole_elimination
#check @V0263Cert.v0263_ngq_step10_frechet_covariance_evolution
#check @V0263Cert.v0263_ngq_step11_cramer_quenched_and_gram_isometry

theorem v0263_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (h_p_sum : sumN S_cnt p_cur = 1)
    (h_P_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩) ∧
    (∀ (Y1 Y2 : Type)
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau sig_pi Delta R_act : ℝ),
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) ∧
    force_pi sig_pi rho Delta R_act = (rho * Delta * R_act) * (1 / sig_pi ^ 2) ∧
    (i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2 ∧
    (c_i + u_i + v_i * F) * (i_t + gamma * rho * F) =
      (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
        (v_i * gamma * rho) * F ^ 2 ∧
    (c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * F ^ 2) ∧
    (∀ (L N M D4 B : ℕ)
    (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ)
    (phi psi feat4 : ℕ → ℕ → Vec)
    (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param4)
    (aux_path : ℕ → AuxFieldsB)
    (F4_path fl4_path fhat4_path : ℕ → ℕ → ℝ)
    (s_of s_next_of s4_of : ℕ → ℕ → ℕ),
      sumN L (fun n =>
      S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n) (F4_path n)
        (fl4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n))
    =
    sumN L (fun n =>
      S_kin_4sec_step N M D4 B b_mu b_aux4 (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n) (fl4_path n) (fhat4_path n))
    + sumN L (fun n =>
      S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R (X_path n) (Xhat_path n)
        (aux_path n) (F4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n))) ∧
    (∀ (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i),
      S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) ∧
    (∀ (B : ℕ) (eta_f sig_pi2 gamma : ℝ) (hsp2 : sig_pi2 ≠ 0)
    (kw kpi keta fη Fπ i_b sp_b rho_b : ℕ → ℝ)
    (hkw : ∀ b, b < B → kw b = fη b)
    (hkpi : ∀ b, b < B → kpi b = Fπ b)
    (hketa : ∀ b, b < B → keta b = i_b b + gamma * rho_b b * fη b - sp_b b),
      (step05_Qww B kw
        = (1 / (B : ℝ)) * sumN B (fun b => (fη b) ^ 2))
    ∧ (step05_Qpp B kpi
        = (1 / (B : ℝ)) * sumN B (fun b => (Fπ b) ^ 2))
    ∧ (step05_Qwp B kw kpi
        = (1 / (B : ℝ)) * sumN B (fun b => fη b * Fπ b))
    ∧ (step05_Qeta B keta
        = (1 / (B : ℝ)) * sumN B
            (fun b => (i_b b + gamma * rho_b b * fη b - sp_b b) ^ 2))
    ∧ (step05_Qweta B kw keta
        = (1 / (B : ℝ)) * sumN B
            (fun b => fη b * (i_b b + gamma * rho_b b * fη b - sp_b b)))
    ∧ (step05_Qpieta B kpi keta
        = (1 / (B : ℝ)) * sumN B
            (fun b => Fπ b * (i_b b + gamma * rho_b b * fη b - sp_b b)))
    ∧ (sumN B (fun b => (eta_f * ((i_b b - sp_b b) + gamma * rho_b b * fη b)) ^ 2)
        = sumN B
            (fun b => (eta_f ^ 2) *
              ((i_b b - sp_b b) ^ 2
                + 2 * gamma * rho_b b * fη b * (i_b b - sp_b b)
                + (gamma ^ 2) * ((rho_b b) ^ 2) * ((fη b) ^ 2))))) ∧
    (∀ (N B : ℕ) (hB : 0 < B) (P : Param4)
    (y : ℕ → ℕ → Vec) (ell : ℕ → ℝ),
      step06_pair N B (step06_lambda B y (step06_mOfP P)) +
      step06_AC N B (step06_lambda B y (step06_mOfP P)) (step06_mOfP P) +
      sumN B (fun b => step06_traj N ell y (step06_lambda B y (step06_mOfP P)) b) =
    sumN B (fun b => step06_GA N ell (step06_lambda B y (step06_mOfP P)) b)) ∧
    (∀ (N S_cnt : ℕ) (inv_sN : ℝ)
    (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (h_w : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)),
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)) ∧
    (∀ (Q S : ℕ)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet_pos : 0 < Hdd * Htt - Hdt ^ 2)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1)
    (p : Param4) (v : Vec),
      let detH : ℝ := Hdd * Htt - Hdt ^ 2
    let aD : ℝ := (Htt * uD - Hdt * utau) / detH
    let atau : ℝ := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i)) ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (dot S (fun j => p.p4_w j + p.p4_pi j + p.p4_mu j + p.p4_aux j) v =
      dot S p.p4_w v + dot S p.p4_pi v + dot S p.p4_mu v + dot S p.p4_aux v)) ∧
    (∀ (Q : ℕ) (tau xi sig_pi sig_mu B_tau C_bound : ℝ)
    (wq rho_q : ℕ → ℝ)
    (hsig_pi : 0 < sig_pi)
    (hgap : sig_pi < sig_mu)
    (hBtau : 0 ≤ B_tau)
    (hw_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_nonneg : ∀ q, q < Q → 0 ≤ rho_q q)
    (hrho_ub : ∀ q, q < Q → rho_q q ≤ C_bound)
    (hsurplus : 0 ≤ sumN Q (fun q => wq q * (C_bound - rho_q q))),
      ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
        = - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧ (sumN Q (fun q => wq q * rho_q q) ≤ C_bound)) ∧
    (∀ (Q : ℕ) (wq : Vec) (z dz : ℕ → Vec) (i k : ℕ),
      let z_bar := fun r => sumN Q (fun q => wq q * z q r)
    let dz_bar := fun r => sumN Q (fun q => wq q * dz q r)
    let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s))
    let C_ng := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s))
    let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s))
    let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s
    (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) ∧
    (sumN Q (fun q => wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) * ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) ∧
    (M_next k i = M_next i k)) ∧
    (∀ (Q S_cnt N : ℕ) (F_vec cw_norm_vec : Vec)
    (F_star c_star inv_N : ℝ) (Phi Psi M1 M2 : Mat) (hQ2 : 2 ≤ Q),
      let omega_raw := fun q =>
      quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star
    let Z_norm := sumN Q omega_raw
    let w_R_q := fun q => omega_raw q / Z_norm
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2
    let K_L := gram_from_Phi N inv_N Phi
    let K_R := gram_from_Phi N inv_N Psi
    (∀ q, 0 < omega_raw q ∧ omega_raw q ≤ 1) ∧
    (0 < Z_norm ∧ sumN Q w_R_q = 1) ∧
    (0 < 1 - sumN Q (fun q => (w_R_q q) ^ 2)) ∧
    (frob_inner N P1 P2 =
      sumN S_cnt (fun s1 =>
        sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 =>
            sumN S_cnt (fun t2 =>
              K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))) := by
  exact ⟨v0263_ngq_step01_markov_trace_fgf,
          v0263_ngq_step02_dirac_and_kesten_step,
          v0263_ngq_step03_fourier_trace_split,
          v0263_ngq_step04_trace_36_term_expansion,
          v0263_ngq_step05_trace_Q_parameters,
          v0263_ngq_step06_weighted_macro_split,
          v0263_ngq_step07_kernel_span_projection,
          v0263_ngq_step08_functional_measure_pushforward,
          v0263_ngq_step09_compact_measure_pole_elimination,
          v0263_ngq_step10_frechet_covariance_evolution,
          v0263_ngq_step11_cramer_quenched_and_gram_isometry⟩

end V0263Cert
