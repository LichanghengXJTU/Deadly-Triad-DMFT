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
namespace V0166Cert
open DMFTFoundations

#check @V0166Cert.v0166_ngq_step01_markov_trace_fgf
#check @V0166Cert.v0166_ngq_step02_dirac_and_kesten_step
#check @V0166Cert.v0166_ngq_step03_fourier_trace_split
#check @V0166Cert.v0166_ngq_step04_trace_36_term_expansion
#check @V0166Cert.v0166_ngq_step05_trace_Q_parameters
#check @V0166Cert.v0166_ngq_step06_weighted_macro_split
#check @V0166Cert.v0166_ngq_step07_kernel_span_projection
#check @V0166Cert.v0166_ngq_step08_functional_measure_pushforward
#check @V0166Cert.v0166_ngq_step09_compact_measure_pole_elimination
#check @V0166Cert.v0166_ngq_step10_frechet_covariance_evolution
#check @V0166Cert.v0166_ngq_step11_cramer_quenched_and_gram_isometry

theorem v0166_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M S_cnt : ℕ)
    (p_cur : Vec) (P_mu : Mat)
    (h_mass : sumN S_cnt p_cur = 1)
    (h_row : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu s sp) = 1)
    (X_traj : Omega → ℕ → Param3),
      (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩)) ∧
    (∀ {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (i_t gamma F c_i c_j u_i u_j v_i v_j tau : ℝ),
      let F_next := i_t + gamma * rho * F;
    let c_next_i := c_i + u_i + v_i * F;
    let c_next_j := c_j + u_j + v_j * F;
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act =
      (rho * Delta * R_act) * (1 / sig_pi ^ 2)) ∧
    (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    (c_next_i * F_next =
      (c_i + u_i) * i_t +
      ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
      (v_i * gamma * rho) * F ^ 2) ∧
    (c_next_i * c_next_j =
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
    (∀ (B : ℕ) (kc ka gw gp : Vec) (K : Mat),
      let invB2 : ℝ := (1 : ℝ) / ((B : ℝ) * (B : ℝ))
    let qww : ℝ :=
      invB2 * blin B B K (fun b => kc b * gw b) (fun c => kc c * gw c)
    let qpp : ℝ :=
      invB2 * blin B B K (fun b => ka b * gp b) (fun c => ka c * gp c)
    let qwp : ℝ :=
      invB2 * blin B B K (fun b => kc b * gw b) (fun c => ka c * gp c)
    qww + qpp + qwp =
      invB2 * (
        sumN B (fun b =>
          (kc b * kc b * gw b * gw b +
            ka b * ka b * gp b * gp b +
            kc b * ka b * gw b * gp b) * K b b)
        + sumN B (fun b =>
          sumN B (fun c =>
            (kc b * kc c * gw b * gw c +
              ka b * ka c * gp b * gp c +
              kc b * ka c * gw b * gp c) * K b c)
          - (kc b * kc b * gw b * gw b +
              ka b * ka b * gp b * gp b +
              kc b * ka b * gw b * gp b) * K b b))) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec)
    (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP) (hB : 0 < B)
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
      sumN B (fun b =>
        S_traj_single_exponent
          (kw / Real.sqrt (B : ℝ))
          (kpi / Real.sqrt (B : ℝ))
          (kmu / Real.sqrt (B : ℝ))
          (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB
        (kw / Real.sqrt (B : ℝ)) (Fw b) (yD b) inv_sN gamma
        (kpi / Real.sqrt (B : ℝ)) (Fpi b)
        (kmu / Real.sqrt (B : ℝ)) (Fmu b) (ytau b) inv_sM
        w_R X Xhat)) ∧
    (∀ (N S_cnt s : ℕ) (inv_sN : ℝ)
    (w_vec c_w : Vec) (Phi : Mat)
    (hrep : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)),
      inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)) ∧
    (∀ (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (Q S_cnt : ℕ) (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z_next : ℕ → Vec) (i k : ℕ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S_cnt (fun s => ind_state q s) = 1),
      let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 ∧
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
       sumN Q (fun q => wq q * z_next q i) ∧
     sumN S_cnt (fun s =>
       sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
       sumN Q (fun q => wq q * (z_next q i * z_next q k)))) ∧
    (∀ (Q : ℕ) (wq rho_q : ℕ → ℝ) (xi tau C_bound : ℝ)
    (hw_sum : sumN Q wq = 1)
    (hw_nonneg : ∀ q, q < Q → 0 ≤ wq q)
    (hrho_le : ∀ q, q < Q → rho_q q ≤ C_bound),
      (1 / 2 : ℝ) * xi ^ 2 - (25 / 32 : ℝ) * (xi + tau) ^ 2
      = -(9 / 32 : ℝ) * (xi + (25 / 9 : ℝ) * tau) ^ 2
        + (25 / 18 : ℝ) * tau ^ 2 ∧
    sumN Q (fun q => wq q * rho_q q) ≤ C_bound) ∧
    (∀ (Q : ℕ) (wq : Vec) (z dz : ℕ → Vec) (i k : ℕ),
      let z_bar := fun r => sumN Q (fun q => wq q * z q r)
    let dz_bar := fun r => sumN Q (fun q => wq q * dz q r)
    let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s))
    let C_ng := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s))
    let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s))
    let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s
    (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) ∧
    (sumN Q (fun q => wq q *
      ((z q i + dz q i) - (z_bar i + dz_bar i)) *
      ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) ∧
    (M_next k i = M_next i k)) ∧
    (∀ (Q S_cnt N : ℕ) (F_vec cw_norm_vec : Vec) (F_star c_star inv_N : ℝ)
    (Phi Psi M1 M2 : Mat) (hQ2 : 2 ≤ Q),
      let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star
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
  exact ⟨v0166_ngq_step01_markov_trace_fgf,
          v0166_ngq_step02_dirac_and_kesten_step,
          v0166_ngq_step03_fourier_trace_split,
          v0166_ngq_step04_trace_36_term_expansion,
          v0166_ngq_step05_trace_Q_parameters,
          v0166_ngq_step06_weighted_macro_split,
          v0166_ngq_step07_kernel_span_projection,
          v0166_ngq_step08_functional_measure_pushforward,
          v0166_ngq_step09_compact_measure_pole_elimination,
          v0166_ngq_step10_frechet_covariance_evolution,
          v0166_ngq_step11_cramer_quenched_and_gram_isometry⟩

end V0166Cert
