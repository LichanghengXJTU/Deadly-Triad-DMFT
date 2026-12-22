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
namespace V0102Cert
open DMFTFoundations

#check @V0102Cert.v0102_ngq_step01_markov_trace_fgf
#check @V0102Cert.v0102_ngq_step02_dirac_and_kesten_step
#check @V0102Cert.v0102_ngq_step03_fourier_trace_split
#check @V0102Cert.v0102_ngq_step04_trace_36_term_expansion
#check @V0102Cert.v0102_ngq_step05_trace_Q_parameters
#check @V0102Cert.v0102_ngq_step06_weighted_macro_split
#check @V0102Cert.v0102_ngq_step07_kernel_span_projection
#check @V0102Cert.v0102_ngq_step08_functional_measure_pushforward
#check @V0102Cert.v0102_ngq_step09_compact_measure_pole_elimination
#check @V0102Cert.v0102_ngq_step10_frechet_covariance_evolution
#check @V0102Cert.v0102_ngq_step11_cramer_quenched_and_gram_isometry

theorem v0102_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (p_cur : Vec)
    (P_pi P_mu0 : ℕ → ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hpi : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_pi s sp) = 1)
    (hmu0 : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu0 s sp) = 1)
    (hp : sumN S_cnt p_cur = 1),
      (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩) ∧
    ((∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) ∧
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1) ∧
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
     let pi_val  := gauss_pdf m_pi sig_pi a
     let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
     (rho_val = rho_mix_rational eps L_ratio) ∧
     (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
     ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
     (mu_val * rho_val = pi_val ∧
      mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val))) ∧
    (∀ (N M B : ℕ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (sig_pi rho Delta R_act : ℝ)
    (i_t gamma F c_i c_j u_i u_j v_i v_j tau : ℝ),
      (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act * (1 / sig_pi ^ 2)) ∧
    ((i_t + gamma * rho * F) ^ 2 =
      i_t ^ 2 + 2 * gamma * i_t * rho * F + gamma ^ 2 * rho ^ 2 * F ^ 2) ∧
    (((c_i + u_i + v_i * F) * (i_t + gamma * rho * F)) =
      (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
        (v_i * gamma * rho) * F ^ 2) ∧
    (((c_i + u_i + v_i * F) * (c_j + u_j + v_j * F)) =
      (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F + (v_i * v_j) * F ^ 2)) ∧
    (∀ (L N M D4 B : ℕ)
    (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ)
    (phi psi feat4 : ℕ → ℕ → Vec)
    (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param4)
    (aux_path : ℕ → AuxFieldsB)
    (F4_path fl4_path fhat4_path : ℕ → ℕ → ℝ)
    (s_of s_next_of s4_of : ℕ → ℕ → ℕ),
      sumN L
      (fun n =>
        S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
          (phi n) (psi n) (feat4 n) w_R
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
          (aux_path n) (F4_path n) (fl4_path n) (fhat4_path n)
          (s_of n) (s_next_of n) (s4_of n)) =
    sumN L
      (fun n =>
        S_kin_4sec_step N M D4 B b_mu b_aux4
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
          (aux_path n) (fl4_path n) (fhat4_path n)) +
    sumN L
      (fun n =>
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
    (∀ (N M B : ℕ)
    (eta_w eta_pi eta_f sig_pi2 gamma : ℝ) (hsp : sig_pi2 ≠ 0)
    (F feta iNext fNext rho Delta R : ℕ → ℝ)
    (x : ℕ → ℝ) (s sNext : ℕ → ℕ),
      (Step05_Qscaled B (Step05_Kseq x s s)
        (Step05_aw B N eta_w) (Step05_aw B N eta_w)
        (Step05_kcVec F rho Delta) (Step05_kcVec F rho Delta) =
      (eta_w ^ 2 / ((B : ℝ) ^ 2 * (N : ℝ))) *
        Step05_Qdouble B (Step05_Kseq x s s)
          (Step05_kcVec F rho Delta) (Step05_kcVec F rho Delta))
    ∧
    (Step05_Qscaled B (Step05_Kseq x s s)
        (Step05_ap B M eta_pi sig_pi2) (Step05_ap B M eta_pi sig_pi2)
        (Step05_kaVec feta rho Delta R) (Step05_kaVec feta rho Delta R) =
      (eta_pi ^ 2 / ((B : ℝ) ^ 2 * (M : ℝ) * sig_pi2 ^ 2)) *
        Step05_Qdouble B (Step05_Kseq x s s)
          (Step05_kaVec feta rho Delta R) (Step05_kaVec feta rho Delta R))
    ∧
    (Step05_Qscaled B (Step05_Kseq x s s)
        (Step05_aw B N eta_w) (Step05_ap B M eta_pi sig_pi2)
        (Step05_kcVec F rho Delta) (Step05_kaVec feta rho Delta R) =
      (eta_w * eta_pi /
          ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ) * sig_pi2)) *
        Step05_Qdouble B (Step05_Kseq x s s)
          (Step05_kcVec F rho Delta) (Step05_kaVec feta rho Delta R))
    ∧
    (Step05_Qscaled B (Step05_Kseq x sNext sNext)
        (Step05_ae B M eta_f) (Step05_ae B M eta_f)
        (Step05_resVec iNext feta fNext rho gamma)
        (Step05_resVec iNext feta fNext rho gamma) =
      (eta_f ^ 2 / ((B : ℝ) ^ 2 * (M : ℝ))) *
        Step05_Qdouble B (Step05_Kseq x sNext sNext)
          (Step05_resVec iNext feta fNext rho gamma)
          (Step05_resVec iNext feta fNext rho gamma))
    ∧
    (Step05_Qscaled B (Step05_Kseq x s sNext)
        (Step05_aw B N eta_w) (Step05_ae B M eta_f)
        (Step05_kcVec F rho Delta) (Step05_resVec iNext feta fNext rho gamma) =
      ((-eta_w * eta_f) /
          ((B : ℝ) ^ 2 * Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ))) *
        Step05_Qdouble B (Step05_Kseq x s sNext)
          (Step05_kcVec F rho Delta) (Step05_resVec iNext feta fNext rho gamma))
    ∧
    (Step05_Qscaled B (Step05_Kseq x s sNext)
        (Step05_ap B M eta_pi sig_pi2) (Step05_ae B M eta_f)
        (Step05_kaVec feta rho Delta R) (Step05_resVec iNext feta fNext rho gamma) =
      ((-eta_pi * eta_f) / ((B : ℝ) ^ 2 * (M : ℝ) * sig_pi2)) *
        Step05_Qdouble B (Step05_Kseq x s sNext)
          (Step05_kaVec feta rho Delta R) (Step05_resVec iNext feta fNext rho gamma))
    ∧
    (sumN B (fun b =>
        (eta_f * Step05_resVec iNext feta fNext rho gamma b) *
          (eta_f * Step05_resVec iNext feta fNext rho gamma b)) =
      sumN B (fun b =>
        eta_f ^ 2 *
          ((iNext b - fNext b) ^ 2 +
            2 * gamma * rho b * feta b * (iNext b - fNext b) +
            gamma ^ 2 * (rho b) ^ 2 * (feta b) ^ 2)))) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP) (hB : 0 < B)
    (hDD : OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w)
    (hDtau : OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu)
    (hTautau : OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
    (hUwD : OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w)
    (hUwtau : OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu)
    (hUpiD : OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi)
    (hUpitau : OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi)
    (hUmuD : OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu)
    (hUmutau : OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
    (hQww : (B : ℝ) * OP.Q_ww = sumN B (fun b => Fw b * Fw b))
    (hQpipi : (B : ℝ) * OP.Q_pipi = sumN B (fun b => Fpi b * Fpi b))
    (hQmumu : (B : ℝ) * OP.Q_mumu = sumN B (fun b => Fmu b * Fmu b))
    (hQwpi : (B : ℝ) * OP.Q_wpi = sumN B (fun b => Fw b * Fpi b))
    (hQwmu : (B : ℝ) * OP.Q_wmu = sumN B (fun b => Fw b * Fmu b))
    (hQpimu : (B : ℝ) * OP.Q_pimu = sumN B (fun b => Fpi b * Fmu b)),
      S_collective_pair (B : ℝ) OP L
      + S_AC_exponent N M KB (B : ℝ) inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L
      + sumN B (fun b =>
          S_traj_single_exponent
            (kw / Real.sqrt (B : ℝ))
            (kpi / Real.sqrt (B : ℝ))
            (kmu / Real.sqrt (B : ℝ))
            (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
      sumN B (fun b =>
          S_GA_expanded_RHS N M KB
            (kw / Real.sqrt (B : ℝ))
            (Fw b) (yD b) inv_sN gamma
            (kpi / Real.sqrt (B : ℝ))
            (Fpi b)
            (kmu / Real.sqrt (B : ℝ))
            (Fmu b) (ytau b) inv_sM w_R X Xhat)) ∧
    (∀ (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (h_w : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)),
      inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt
        (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)) ∧
    (∀ (Q S N : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (wq : Vec) (ind_state : ℕ → ℕ → ℝ) (z : ℕ → Vec)
    (p4 : Param4) (i k : ℕ)
    (hw : sumN Q wq = 1)
    (hind : ∀ q, q < Q → sumN S (fun s => ind_state q s) = 1),
      ((Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2)) =
      (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
       utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))
    ∧
    (sumN S (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1
     ∧
     sumN S (fun s => sumN Q (fun q =>
         wq q * ind_state q s * Step08_shift N p4 z q i))
       = sumN Q (fun q => wq q * Step08_shift N p4 z q i)
     ∧
     sumN S (fun s => sumN Q (fun q =>
         wq q * ind_state q s *
           (Step08_shift N p4 z q i * Step08_shift N p4 z q k)))
       = sumN Q (fun q =>
           wq q * (Step08_shift N p4 z q i * Step08_shift N p4 z q k)))) ∧
    (∀ (Q B : ℕ) (eps m_pi m_mu0 sig_pi sig_mu0 : ℝ)
    (a w : ℕ → ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hw : ∀ i, i < Q → 0 ≤ w i),
      0 < Step09_c eps ∧
    (∀ i, i < Q →
      0 < Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i ∧
      Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i ≤ Step09_c eps) ∧
    (∀ i, i < Q →
      Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 a i *
        (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i) ^ 2 ≤
      Step09_c eps * Step09_pi m_pi sig_pi a i) ∧
    (sumN Q (fun i => w i *
        (Step09_mu eps m_pi m_mu0 sig_pi sig_mu0 a i *
          (Step09_rho eps m_pi m_mu0 sig_pi sig_mu0 a i) ^ 2)) ≤
      Step09_c eps * sumN Q (fun i => w i * Step09_pi m_pi sig_pi a i)) ∧
    ((1 : ℝ) / (1 - (1 / 4 : ℝ)) = (4 : ℝ) / 3) ∧
    ((Step09_c (1 / 4 : ℝ)) ^ (2 * B) = ((4 : ℝ) / 3) ^ (2 * B))) ∧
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
  (frob_inner N P1 P2 = sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))) := by
  exact ⟨v0102_ngq_step01_markov_trace_fgf,
          v0102_ngq_step02_dirac_and_kesten_step,
          v0102_ngq_step03_fourier_trace_split,
          v0102_ngq_step04_trace_36_term_expansion,
          v0102_ngq_step05_trace_Q_parameters,
          v0102_ngq_step06_weighted_macro_split,
          v0102_ngq_step07_kernel_span_projection,
          v0102_ngq_step08_functional_measure_pushforward,
          v0102_ngq_step09_compact_measure_pole_elimination,
          v0102_ngq_step10_frechet_covariance_evolution,
          v0102_ngq_step11_cramer_quenched_and_gram_isometry⟩

end V0102Cert
