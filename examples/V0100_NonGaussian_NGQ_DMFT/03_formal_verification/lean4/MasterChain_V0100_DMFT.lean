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
namespace V0100Cert
open DMFTFoundations

#check @V0100Cert.v0100_ngq_step01_markov_trace_fgf
#check @V0100Cert.v0100_ngq_step02_dirac_and_kesten_step
#check @V0100Cert.v0100_ngq_step03_fourier_trace_split
#check @V0100Cert.v0100_ngq_step04_trace_36_term_expansion
#check @V0100Cert.v0100_ngq_step05_trace_Q_parameters
#check @V0100Cert.v0100_ngq_step06_weighted_macro_split
#check @V0100Cert.v0100_ngq_step07_kernel_span_projection
#check @V0100Cert.v0100_ngq_step08_functional_measure_pushforward
#check @V0100Cert.v0100_ngq_step09_compact_measure_pole_elimination
#check @V0100Cert.v0100_ngq_step10_frechet_covariance_evolution
#check @V0100Cert.v0100_ngq_step11_cramer_quenched_and_gram_isometry

theorem v0100_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (S_cnt : ℕ) (eps : ℝ) (p_cur : Vec)
    (P_pi P_mu0 : ℕ → ℕ → ℝ)
    (hpi : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_pi s sp) = 1)
    (hmu0 : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu0 s sp) = 1)
    (hp : sumN S_cnt p_cur = 1)
    (m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0),
      (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩) ∧
    ((∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) ∧
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1) ∧
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
     let pi_val  := gauss_pdf m_pi sig_pi a
     let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
     (rho_val = rho_mix_rational eps L_ratio) ∧ (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
     ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
     (mu_val * rho_val = pi_val ∧ mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val))) ∧
    (∀ {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau sig_pi Delta R_act : ℝ),
      (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    (let F_next := i_t + gamma * rho * F;
     let c_next_i := c_i + u_i + v_i * F;
     let c_next_j := c_j + u_j + v_j * F;
     (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
     (c_next_i * F_next =
        (c_i + u_i) * i_t +
          ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
          (v_i * gamma * rho) * F ^ 2) ∧
     (c_next_i * c_next_j =
        (c_i + u_i) * (c_j + u_j) +
          ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
          (v_i * v_j) * F ^ 2))) ∧
    (∀ (L N M B : ℕ)
    (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec)
    (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ),
      sumN L
      (fun n =>
        S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
          (phi n) (psi n) w_R
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
          (aux_path n) (s_of n) (s_next_of n)) =
    sumN L
      (fun n =>
        S_kin_src_aux_step N M B b_mu
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
          (aux_path n)) +
    sumN L
      (fun n =>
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
    (∀ (B : ℕ) (K : Mat) (kc ka : Vec)
    (hK : ∀ i j, i < B → j < B → K i j = K j i),
      Step05_Qww B K (fun b => kc b + ka b) =
      Step05_Qww B K kc + Step05_Qpipi B K ka +
        2 * Step05_Qwpi B K kc ka) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP)
    (hB : 0 < B)
    (h_H_DD : OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w)
    (h_H_Dtau : OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu)
    (h_H_tautau : OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
    (h_U_wD : OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w)
    (h_U_wtau : OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu)
    (h_U_piD : OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi)
    (h_U_pitau : OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi)
    (h_U_muD : OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu)
    (h_U_mutau : OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
    (h_Q_ww : (B : ℝ) * OP.Q_ww = sumN B (fun b => Fw b * Fw b))
    (h_Q_pipi : (B : ℝ) * OP.Q_pipi = sumN B (fun b => Fpi b * Fpi b))
    (h_Q_mumu : (B : ℝ) * OP.Q_mumu = sumN B (fun b => Fmu b * Fmu b))
    (h_Q_wpi : (B : ℝ) * OP.Q_wpi = sumN B (fun b => Fw b * Fpi b))
    (h_Q_wmu : (B : ℝ) * OP.Q_wmu = sumN B (fun b => Fw b * Fmu b))
    (h_Q_pimu : (B : ℝ) * OP.Q_pimu = sumN B (fun b => Fpi b * Fmu b)),
      S_collective_pair (B : ℝ) OP L +
      S_AC_exponent N M KB (B : ℝ) inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
      sumN B (fun b => S_traj_single_exponent
        (kw / Real.sqrt (B : ℝ))
        (kpi / Real.sqrt (B : ℝ))
        (kmu / Real.sqrt (B : ℝ))
        (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b => S_GA_expanded_RHS N M KB
      (kw / Real.sqrt (B : ℝ)) (Fw b) (yD b) inv_sN gamma
      (kpi / Real.sqrt (B : ℝ)) (Fpi b)
      (kmu / Real.sqrt (B : ℝ)) (Fmu b)
      (ytau b) inv_sM w_R X Xhat)) ∧
    (∀ (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hrep : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)),
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)) ∧
    (∀ (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1),
      (let detH := Hdd * Htt - Hdt ^ 2;
     let aD := (Htt * uD - Hdt * utau) / detH;
     let atau := (-Hdt * uD + Hdd * utau) / detH;
     (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) ∧
     (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) ∧
    sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s *
        (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))) ∧
    (∀ (N B : ℕ) (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (L Q rho_batch : ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1) (hepsq : eps = 1 / 4)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hL : ∀ i, i < N → 0 < L i)
    (hQsum : sumN N Q = 1)
    (hW : sumN N (fun i => Q i * step09_rho eps (L i)) ≤ 1 / (1 - eps))
    (hrhob : ∀ b, b < B → 0 < rho_batch b ∧ rho_batch b ≤ 1 / (1 - eps)),
      (∀ i, i < N →
        0 < step09_rho eps (L i) ∧
        step09_rho eps (L i) ≤ 1 / (1 - eps) ∧
        (1 / (1 - eps) - step09_rho eps (L i)) =
          eps / ((1 - eps) * ((1 - eps) * L i + eps)) ∧
        step09_rho eps (L i) ^ 2 ≤
          step09_rho eps (L i) / (1 - eps) ∧
        0 < (1 - eps) * L i + eps) ∧
    ((1 : ℝ) / (1 - eps) = 4 / 3) ∧
    (sumN N (fun i => Q i * (1 / (1 - eps))) = 1 / (1 - eps)) ∧
    (sumN N (fun i => Q i * step09_rho eps (L i)) ≤ 4 / 3) ∧
    (step09_prod B (fun b => rho_batch b ^ 2) ≤ ((4 : ℝ) / 3) ^ (2 * B))) ∧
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
  exact ⟨v0100_ngq_step01_markov_trace_fgf,
          v0100_ngq_step02_dirac_and_kesten_step,
          v0100_ngq_step03_fourier_trace_split,
          v0100_ngq_step04_trace_36_term_expansion,
          v0100_ngq_step05_trace_Q_parameters,
          v0100_ngq_step06_weighted_macro_split,
          v0100_ngq_step07_kernel_span_projection,
          v0100_ngq_step08_functional_measure_pushforward,
          v0100_ngq_step09_compact_measure_pole_elimination,
          v0100_ngq_step10_frechet_covariance_evolution,
          v0100_ngq_step11_cramer_quenched_and_gram_isometry⟩

end V0100Cert
