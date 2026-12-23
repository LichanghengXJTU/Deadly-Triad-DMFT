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
namespace V0259Cert
open DMFTFoundations

#check @V0259Cert.v0259_ngq_step01_markov_trace_fgf
#check @V0259Cert.v0259_ngq_step02_dirac_and_kesten_step
#check @V0259Cert.v0259_ngq_step03_fourier_trace_split
#check @V0259Cert.v0259_ngq_step04_trace_36_term_expansion
#check @V0259Cert.v0259_ngq_step05_trace_Q_parameters
#check @V0259Cert.v0259_ngq_step06_weighted_macro_split
#check @V0259Cert.v0259_ngq_step07_kernel_span_projection
#check @V0259Cert.v0259_ngq_step08_functional_measure_pushforward
#check @V0259Cert.v0259_ngq_step09_compact_measure_pole_elimination
#check @V0259Cert.v0259_ngq_step10_frechet_covariance_evolution
#check @V0259Cert.v0259_ngq_step11_cramer_quenched_and_gram_isometry

theorem v0259_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ) (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hP_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (hp_sum : sumN S_cnt p_cur = 1),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩)) ∧
    (∀ {Y1 Y2 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (i_t gamma F c_i c_j u_i u_j v_i v_j tau : ℝ),
      (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act
      = rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho * F) ^ 2
      = i_t ^ 2 + 2 * gamma * i_t * rho * F
        + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    (((c_i + u_i + v_i * F) * (i_t + gamma * rho * F))
      = (c_i + u_i) * i_t
        + ((c_i + u_i) * gamma * rho + v_i * i_t) * F
        + (v_i * gamma * rho) * F ^ 2) ∧
    (((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F))
      = (c_i + u_i) * (c_j + u_j)
        + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F
        + (v_i * v_j) * F ^ 2)) ∧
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
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        (F4_path n) (fl4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n))
    =
    sumN L (fun n =>
      S_kin_4sec_step N M D4 B b_mu b_aux4
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)
        (fl4_path n) (fhat4_path n))
    +
    sumN L (fun n =>
      S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (Xhat_path n) (aux_path n)
        (F4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n))) ∧
    (∀ (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i),
      S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) ∧
    (∀ (B : ℕ)
    (Fw Fpi Feta : ℕ → ℝ)
    (cww cwpi cpipi ceta cweta cpieta : ℝ)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma : ℝ)
    (hsp2 : sig_pi2 ≠ 0),
      (sumN B (fun b => Fw b * Fw b) = sumN B (fun b => (Fw b) ^ 2)) ∧
    (sumN B (fun b => Fpi b * Fpi b) = sumN B (fun b => (Fpi b) ^ 2)) ∧
    (sumN B (fun b => Fw b * Fpi b) = sumN B (fun b => Fpi b * Fw b)) ∧
    (sumN B (fun b => Feta b * Feta b) = sumN B (fun b => (Feta b) ^ 2)) ∧
    (sumN B (fun b => Fw b * Feta b) = sumN B (fun b => Feta b * Fw b)) ∧
    (sumN B (fun b => Fpi b * Feta b) = sumN B (fun b => Feta b * Fpi b)) ∧
    (sumN B (fun b =>
        cww * Fw b * Fw b
        + cwpi * (Fw b * Fpi b + Fpi b * Fw b)
        + cpipi * Fpi b * Fpi b
        + ceta * Feta b * Feta b
        + cweta * (Fw b * Feta b + Feta b * Fw b)
        + cpieta * (Fpi b * Feta b + Feta b * Fpi b))
      =
      sumN B (fun b =>
        cww * (Fw b) ^ 2
        + 2 * cwpi * (Fw b * Fpi b)
        + cpipi * (Fpi b) ^ 2
        + ceta * (Feta b) ^ 2
        + 2 * cweta * (Fw b * Feta b)
        + 2 * cpieta * (Fpi b * Feta b))) ∧
    ((eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) ^ 2 =
      (eta_f ^ 2) *
        ((i_sp - f_sp) ^ 2
          + 2 * gamma * rho * f_s * (i_sp - f_sp)
          + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
    ((eta_w * kc_v * rho * delta) *
        (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
      (eta_w * eta_f) *
        (kc_v * rho * delta * (i_sp - f_sp)
          + gamma * kc_v * (rho ^ 2) * delta * f_s)) ∧
    (((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) *
        (eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) =
      (eta_pi * eta_f / sig_pi2) *
        (ka_v * rho * delta * R_act * (i_sp - f_sp)
          + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ) (OP : CollectiveOP) (L : ConjugateOP)
    (hB : 0 < B)
    (hH_DD : OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w)
    (hH_Dtau : OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu)
    (hH_tautau : OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
    (hU_wD : OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w)
    (hU_wtau : OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu)
    (hU_piD : OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi)
    (hU_pitau : OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi)
    (hU_muD : OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu)
    (hU_mutau : OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
    (hQ_ww : (B : ℝ) * OP.Q_ww = sumN B (fun b => Fw b * Fw b))
    (hQ_pipi : (B : ℝ) * OP.Q_pipi = sumN B (fun b => Fpi b * Fpi b))
    (hQ_mumu : (B : ℝ) * OP.Q_mumu = sumN B (fun b => Fmu b * Fmu b))
    (hQ_wpi : (B : ℝ) * OP.Q_wpi = sumN B (fun b => Fw b * Fpi b))
    (hQ_wmu : (B : ℝ) * OP.Q_wmu = sumN B (fun b => Fw b * Fmu b))
    (hQ_pimu : (B : ℝ) * OP.Q_pimu = sumN B (fun b => Fpi b * Fmu b)),
      S_collective_pair (B : ℝ) OP L +
      S_AC_exponent N M KB (B : ℝ) inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
      sumN B (fun b =>
        S_traj_single_exponent (kw / Real.sqrt (B : ℝ)) (kpi / Real.sqrt (B : ℝ)) (kmu / Real.sqrt (B : ℝ))
          (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L)
      =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB (kw / Real.sqrt (B : ℝ)) (Fw b) (yD b) inv_sN gamma
        (kpi / Real.sqrt (B : ℝ)) (Fpi b) (kmu / Real.sqrt (B : ℝ)) (Fmu b) (ytau b) inv_sM w_R X Xhat)) ∧
    (∀ (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (h_w_def : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)),
      inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)) ∧
    (∀ (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec)
    (Hdd Hdt Htt uD utau yD ytau : ℝ) (i k : ℕ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1),
      let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau = yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) = -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (Real.exp (-(1 / 2) * (uD * aD + utau * atau)) =
      Real.exp (-(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
        sumN Q (fun q => wq q * z_next q i) ∧
      sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
        sumN Q (fun q => wq q * (z_next q i * z_next q k)))) ∧
    (∀ (Q : ℕ)
    (wq : ℕ → ℝ)
    (tau_q xi_q : ℕ → ℝ)
    (xi tau C_bound : ℝ)
    (hsum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho : ∀ q, q < Q →
      rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q) ≤ C_bound),
      ((1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = - (9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
          + (25 / 18 : ℝ) * tau ^ 2)
    ∧
    sumN Q (fun q => wq q * rho_compact_R ((4 : ℝ) / 5) (1 : ℝ) (tau_q q) (xi_q q))
      ≤ C_bound) ∧
    (∀ (Q : ℕ) (wq : Vec) (z dz : ℕ → Vec) (i k : ℕ),
      let z_bar := fun r => sumN Q (fun q => wq q * z q r)
    let dz_bar := fun r => sumN Q (fun q => wq q * dz q r)
    let Sig_zz := fun r s =>
      sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s))
    let C_ng := fun r s =>
      sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s))
    let Sig_dd := fun r s =>
      sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s))
    let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s
    (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) ∧
    (sumN Q (fun q =>
        wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) *
          ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) ∧
    (M_next k i = M_next i k)) ∧
    (∀ (Q S_cnt N : ℕ) (F_vec cw_norm_vec : Vec)
  (F_star c_star inv_N : ℝ) (Phi Psi M1 M2 : Mat) (hQ2 : 2 ≤ Q),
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
  (frob_inner N P1 P2 = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))) := by
  exact ⟨v0259_ngq_step01_markov_trace_fgf,
          v0259_ngq_step02_dirac_and_kesten_step,
          v0259_ngq_step03_fourier_trace_split,
          v0259_ngq_step04_trace_36_term_expansion,
          v0259_ngq_step05_trace_Q_parameters,
          v0259_ngq_step06_weighted_macro_split,
          v0259_ngq_step07_kernel_span_projection,
          v0259_ngq_step08_functional_measure_pushforward,
          v0259_ngq_step09_compact_measure_pole_elimination,
          v0259_ngq_step10_frechet_covariance_evolution,
          v0259_ngq_step11_cramer_quenched_and_gram_isometry⟩

end V0259Cert
