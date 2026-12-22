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
namespace V0058Cert
open DMFTFoundations

#check @V0058Cert.v0058_ngq_step01_markov_trace_fgf
#check @V0058Cert.v0058_ngq_step02_dirac_and_kesten_step
#check @V0058Cert.v0058_ngq_step03_fourier_trace_split
#check @V0058Cert.v0058_ngq_step04_trace_36_term_expansion
#check @V0058Cert.v0058_ngq_step05_trace_Q_parameters
#check @V0058Cert.v0058_ngq_step06_weighted_macro_split
#check @V0058Cert.v0058_ngq_step07_kernel_span_projection
#check @V0058Cert.v0058_ngq_step08_functional_measure_pushforward
#check @V0058Cert.v0058_ngq_step09_compact_measure_pole_elimination
#check @V0058Cert.v0058_ngq_step10_frechet_covariance_evolution
#check @V0058Cert.v0058_ngq_step11_cramer_quenched_and_gram_isometry

theorem v0058_complete_dmft_derivation_certified :
    (∀ (S_cnt : ℕ) (p_cur : Vec) (P_mu : Mat)
    (hp_sum : sumN S_cnt p_cur = 1)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    {Omega : Type} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩)) ∧
    (∀ (w_next theta_pi_next theta_mu_next tau : ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (i_t gamma F c_i c_j u_i u_j v_i v_j : ℝ),
      (dirac_eval w_next
        (fun w => dirac_eval theta_pi_next
          (fun th => dirac_eval theta_mu_next
            (fun mu => w + th + mu + tau)))
      = w_next + theta_pi_next + theta_mu_next + tau) ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (i_t + gamma * rho * F) =
      (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
        (v_i * gamma * rho) * F ^ 2) ∧
    ((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * F ^ 2)) ∧
    (∀ (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ),
      sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (aux_path n) (s_of n) (s_next_of n)) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (aux_path n)) +
    sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu
        (phi n) (psi n) w_R
        (X_path n) (Xhat_path n) (aux_path n)
        (s_of n) (s_next_of n))) ∧
    (∀ (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i),
      S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) ∧
    (∀ (N M B : ℕ)
    (hN : N ≠ 0) (hM : M ≠ 0) (hB : B ≠ 0)
    (eta_w eta_pi sig_pi : ℝ)
    (hsig : sig_pi ≠ 0)
    (kc ka rho delta r_act : ℕ → ℝ),
      ((1 / (B : ℝ)) *
        sumN B (fun b =>
          ((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) ^ 2) =
      (eta_w ^ 2 / ((B : ℝ) * (N : ℝ))) *
        sumN B (fun b => (kc b) ^ 2 * (rho b * delta b) ^ 2)) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b =>
          ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b) ^ 2) =
      (eta_pi ^ 2 / ((B : ℝ) * (M : ℝ) * sig_pi ^ 4)) *
        sumN B (fun b => (ka b) ^ 2 * (rho b * delta b * r_act b) ^ 2)) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b =>
          (((eta_w / Real.sqrt (N : ℝ)) * kc b * rho b * delta b) *
            ((eta_pi / (Real.sqrt (M : ℝ) * sig_pi ^ 2)) * ka b * rho b * delta b * r_act b))) =
      (eta_w * eta_pi /
          ((B : ℝ) * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) *
        sumN B (fun b => kc b * ka b * (rho b * delta b) ^ 2 * r_act b))) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP) (hB : 0 < B),
      let B_r := (B : ℝ); let cw := kw / Real.sqrt B_r; let cpi := kpi / Real.sqrt B_r; let cmu := kmu / Real.sqrt B_r
    OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w →
    OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu →
    OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu →
    OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w →
    OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu →
    OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi →
    OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi →
    OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu →
    OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu →
    B_r * OP.Q_ww = sumN B (fun b => Fw b * Fw b) →
    B_r * OP.Q_pipi = sumN B (fun b => Fpi b * Fpi b) →
    B_r * OP.Q_mumu = sumN B (fun b => Fmu b * Fmu b) →
    B_r * OP.Q_wpi = sumN B (fun b => Fw b * Fpi b) →
    B_r * OP.Q_wmu = sumN B (fun b => Fw b * Fmu b) →
    B_r * OP.Q_pimu = sumN B (fun b => Fpi b * Fmu b) →
    S_collective_pair B_r OP L + S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
    sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b => S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) ∧
    (∀ (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hw : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)),
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)) ∧
    (∀ (Q S_cnt : ℕ)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet_pos : Hdd * Htt - Hdt ^ 2 > 0)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1)
    (i k : ℕ),
      (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
       + utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
     = (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)
       / (Hdd * Htt - Hdt ^ 2))
    ∧ sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1
    ∧ sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i))
        = sumN Q (fun q => wq q * z_next q i)
    ∧ sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k)))
        = sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (∀ (Q : ℕ)
    (wq rho_q : ℕ → ℝ)
    (xi tau C_bound : ℝ)
    (hsumw : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_point : ∀ q, q < Q → rho_q q ≤ C_bound)
    (hsum_nonneg : ∀ f : ℕ → ℝ, (∀ q, q < Q → 0 ≤ f q) → 0 ≤ sumN Q f),
      (((1 : ℝ) / 2) * xi ^ 2 - ((25 : ℝ) / 32) * (xi + tau) ^ 2 =
      -((9 : ℝ) / 32) * (xi + ((25 : ℝ) / 9) * tau) ^ 2 +
        ((25 : ℝ) / 18) * tau ^ 2) ∧
    (sumN Q (fun q => wq q * rho_q q) ≤ C_bound)) ∧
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
    (F_star c_star inv_N : ℝ)
    (Phi Psi M1 M2 : Mat) (hQ2 : 2 ≤ Q),
      let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star;
    let Z_norm := sumN Q omega_raw;
    let w_R_q := fun q => omega_raw q / Z_norm;
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1;
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2;
    let K_L := gram_from_Phi N inv_N Phi;
    let K_R := gram_from_Phi N inv_N Psi;
    (∀ q, 0 < omega_raw q ∧ omega_raw q ≤ 1) ∧
    (0 < Z_norm ∧ sumN Q w_R_q = 1) ∧
    (0 < 1 - sumN Q (fun q => (w_R_q q) ^ 2)) ∧
    (frob_inner N P1 P2 =
      sumN S_cnt (fun s1 =>
        sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 =>
            sumN S_cnt (fun t2 =>
              K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))) := by
  exact ⟨v0058_ngq_step01_markov_trace_fgf,
          v0058_ngq_step02_dirac_and_kesten_step,
          v0058_ngq_step03_fourier_trace_split,
          v0058_ngq_step04_trace_36_term_expansion,
          v0058_ngq_step05_trace_Q_parameters,
          v0058_ngq_step06_weighted_macro_split,
          v0058_ngq_step07_kernel_span_projection,
          v0058_ngq_step08_functional_measure_pushforward,
          v0058_ngq_step09_compact_measure_pole_elimination,
          v0058_ngq_step10_frechet_covariance_evolution,
          v0058_ngq_step11_cramer_quenched_and_gram_isometry⟩

end V0058Cert
