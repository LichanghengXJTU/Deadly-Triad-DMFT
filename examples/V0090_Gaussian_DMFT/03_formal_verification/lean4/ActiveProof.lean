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

noncomputable section
namespace V0090Cert
open DMFTFoundations

#check @V0090Cert.v0090_step01_fgf_and_rho_identity
#check @V0090Cert.v0090_step02_dirac_embedding_and_td_decomp
#check @V0090Cert.v0090_step03_multi_iteration_fourier_split
#check @V0090Cert.v0090_step04_gaussian_bilinear_expansion
#check @V0090Cert.v0090_step05_grouped_order_parameters
#check @V0090Cert.v0090_step06_macro_action_three_part_split
#check @V0090Cert.v0090_step07_causal_saddle_reduction
#check @V0090Cert.v0090_step08_dual_hst_and_langevin_grouping
#check @V0090Cert.v0090_step09_tilted_gaussian_and_wick_moments
#check @V0090Cert.v0090_step10_closed_macro_evolution_and_symmetry

theorem v0090_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega) (L N M : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (S_cnt : ℕ) (p_cur : Vec) (P_pi P_mu0 : ℕ → ℕ → ℝ)
    (hpi : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_pi s sp) = 1)
    (hmu0 : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu0 s sp) = 1)
    (hp : sumN S_cnt p_cur = 1),
      (FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal)) ∧
    ((let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
      let pi_val  := gauss_pdf m_pi sig_pi a
      let mu_val  := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
      let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
      (rho_val = rho_mix_rational eps L_ratio) ∧
        (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
        ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
        (mu_val * rho_val = pi_val ∧
          mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val))) ∧
    ((∀ s, s < S_cnt →
        sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) ∧
      sumN S_cnt (fun sp =>
        sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1)) ∧
    (∀ {Y1 Y2 Y3 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (Phi : Param3)
    (N M : ℕ) (gamma : ℝ)
    (phi psi : ℕ → Vec) (w_R : Vec)
    (s s_next t : ℕ)
    (sig_pi rho Delta a m_pi k0 : ℝ),
      (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi Phi.p_w s_next -
        proj_V N phi Phi.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - Phi.p_w j) (phi s) +
          gamma * dot N Phi.p_w (phi s_next)))
    ∧
    (force_pi sig_pi rho Delta (a - m_pi) =
      (rho * Delta) * ((a - m_pi) / (sig_pi ^ 2)))
    ∧
    (k0 * rho *
        (proj_V N phi w_R s + gamma * proj_V N phi Phi.p_w s_next -
          proj_V N phi Phi.p_w s) =
      k0 * (rho *
        ((Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - Phi.p_w j) (phi s) +
            gamma * dot N Phi.p_w (phi s_next)))))
    ∧
    (sumN M (fun j =>
        force_pi sig_pi rho Delta (a - m_pi) *
          (Phi.p_pi j * psi t j)) =
      force_pi sig_pi rho Delta (a - m_pi) * dot M Phi.p_pi (psi t))) ∧
    (∀ (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ),
      sumN L
      (fun n => S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n)) =
    sumN L
      (fun n => S_kin_src_aux_step N M B b_mu
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)) +
    sumN L
      (fun n => S_feature_linear_step N M B gamma cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (Xhat_path n) (aux_path n)
        (s_of n) (s_next_of n))) ∧
    (∀ (D K_dim : ℕ) (L_mat : Mat) (q : Vec)
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i),
      (-(1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
      -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) ∧
    (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (kc ka Gw Gpi : ℕ → ℝ),
      (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (-(1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
      + (-(cw * Fw) * yD * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w - (cw * Fw) * ytau * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu
         - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi - (cpi * Fpi) * ytau * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi
         - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu - (cmu * Fmu) * ytau * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
      + (-(1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N KB.mat_pp Xhat.p_w Xhat.p_w - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu
         - cw * cpi * (Fw * Fpi) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi - cw * cmu * (Fw * Fmu) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu - cpi * cmu * (Fpi * Fmu) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)) ∧
    (sumN B (fun b => (kc b * Gw b) ^ 2) = sumN B (fun b => kc b ^ 2 * Gw b ^ 2)) ∧
    (sumN B (fun b => (ka b * Gpi b) ^ 2) = sumN B (fun b => ka b ^ 2 * Gpi b ^ 2)) ∧
    (sumN B (fun b => (kc b * Gw b) * (ka b * Gpi b)) =
      sumN B (fun b => kc b * ka b * Gw b * Gpi b)) ∧
    (sumN B (fun b => (kc b * Gw b + ka b * Gpi b) ^ 2) =
      sumN B (fun b => kc b ^ 2 * Gw b ^ 2 + 2 * (kc b * Gw b) * (ka b * Gpi b) + ka b ^ 2 * Gpi b ^ 2))) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ) (w_R : Vec)
    (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP) (hB : 0 < B),
      let B_r := (B : ℝ)
    let cw := kw / Real.sqrt B_r
    let cpi := kpi / Real.sqrt B_r
    let cmu := kmu / Real.sqrt B_r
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
    S_collective_pair B_r OP L +
      S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
      sumN B (fun b =>
        S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu
        (Fmu b) (ytau b) inv_sM w_R X Xhat)) ∧
    (∀ (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ) (w_R : Vec) (X Xhat : Param3),
      let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r OP0 L0 = 0) ∧
    (∀ (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3),
      let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau = yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
      -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
      - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
      dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j)
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j)
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) })) ∧
    (∀ (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    {Omega : Type} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ),
      (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
     let pi_val := gauss_pdf m_pi sig_pi a
     let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
     (rho_val = rho_mix_rational eps L_ratio) ∧
     (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
     ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
     (mu_val * rho_val = pi_val ∧
       mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val)) ∧
    ((B2.BSN_E.E_val (fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) = mD) ∧
     (B2.BSN_E.E_val (fun w => mtau + s_t * B2.BSN_Z1 w) = mtau) ∧
     (B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2) = mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) ∧
     (B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) * (mtau + s_t * B2.BSN_Z1 w)) = mD * mtau + a_d * s_t) ∧
     (B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w)) = (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * mtau + 2 * mD * (a_d * s_t)) ∧
     (B2.BSN_E.E_val (fun w => (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 * (mtau + s_t * B2.BSN_Z1 w) ^ 2) = (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) + 4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2))) ∧
    (∀ (D30 B30 : ℕ) (P30 A30 Q1_30 : Mat) (bbar30 : Vec) (i30 k30 : ℕ)
    (hB30 : 0 < B30) (hi30 : i30 < D30) (hk30 : k30 < D30)
    (hsym30 : ∀ r s, r < D30 → s < D30 → P30 r s = P30 s r)
    (D45 : ℕ) (P45 A45 Sigma45 : Mat) (i45 k45 : ℕ)
    (hi45 : i45 < D45) (hk45 : k45 < D45)
    (hsymP45 : ∀ r s, r < D45 → s < D45 → P45 r s = P45 s r)
    (hsymS45 : ∀ r s, r < D45 → s < D45 → Sigma45 r s = Sigma45 s r)
    (S34 : ℕ) (p0_34 p1_34 : Vec) (mu0_34 mu1_34 : ℕ → Vec)
    (W0_34 W1_34 : ℕ → Mat) (i34 k34 : ℕ)
    (hmass34 : sumN S34 (fun s => p0_34 s + p1_34 s) = 1)
    (B37 : ℕ) (c_start37 : Vec) (h_step37 : ℕ → Vec) (i37 j37 : ℕ),
      (let B_r30 := (B30 : ℝ);
     let R_mat30 := mat_mul D30 P30 (mat_trans A30);
     let APA30 := mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30);
     let bbT30 := mat_outer bbar30 bbar30;
     let I_p_A30 := mat_add mat_id A30;
     let D_eff30 := fun r s => (1 / B_r30) * (Q1_30 r s - bbT30 r s - APA30 r s);
     (P30 i30 k30 + R_mat30 i30 k30 + mat_trans R_mat30 i30 k30 + (1 / B_r30) * (Q1_30 i30 k30 - bbT30 i30 k30) + ((B_r30 - 1) / B_r30) * APA30 i30 k30 =
       mat_mul D30 (mat_mul D30 I_p_A30 P30) (mat_trans I_p_A30) i30 k30 + D_eff30 i30 k30) ∧
     (B30 = 1 → mat_mul D30 (mat_mul D30 I_p_A30 P30) (mat_trans I_p_A30) i30 k30 + D_eff30 i30 k30 =
       P30 i30 k30 + mat_mul D30 P30 (mat_trans A30) i30 k30 + mat_mul D30 A30 P30 i30 k30 + Q1_30 i30 k30 - bbT30 i30 k30)) ∧
    ((let P_next45 := mat_add (mat_mul D45 (mat_mul D45 A45 P45) (mat_trans A45)) Sigma45;
      mat_trans P_next45 i45 k45 = P_next45 i45 k45) ∧
     ((let cbar34 := fun r => sumN S34 (fun s => p0_34 s * mu0_34 s r + p1_34 s * mu1_34 s r);
       sumN S34 (fun s => p0_34 s * (W0_34 s i34 k34 + mu0_34 s i34 * mu0_34 s k34) + p1_34 s * (W1_34 s i34 k34 + mu1_34 s i34 * mu1_34 s k34)) - cbar34 i34 * cbar34 k34 =
       sumN S34 (fun s => p0_34 s * (W0_34 s i34 k34 + (mu0_34 s i34 - cbar34 i34) * (mu0_34 s k34 - cbar34 k34)) + p1_34 s * (W1_34 s i34 k34 + (mu1_34 s i34 - cbar34 i34) * (mu1_34 s k34 - cbar34 k34)))) ∧
      (let C_B37 := acc_prefix B37 h_step37;
        (c_start37 i37 + C_B37 i37) * (c_start37 j37 + C_B37 j37) =
        c_start37 i37 * c_start37 j37 + c_start37 i37 * C_B37 j37 + C_B37 i37 * c_start37 j37 +
        sumN B37 (fun k => acc_prefix k h_step37 i37 * h_step37 k j37 + h_step37 k i37 * acc_prefix k h_step37 j37 + h_step37 k i37 * h_step37 k j37))))) := by
  exact ⟨v0090_step01_fgf_and_rho_identity,
          v0090_step02_dirac_embedding_and_td_decomp,
          v0090_step03_multi_iteration_fourier_split,
          v0090_step04_gaussian_bilinear_expansion,
          v0090_step05_grouped_order_parameters,
          v0090_step06_macro_action_three_part_split,
          v0090_step07_causal_saddle_reduction,
          v0090_step08_dual_hst_and_langevin_grouping,
          v0090_step09_tilted_gaussian_and_wick_moments,
          v0090_step10_closed_macro_evolution_and_symmetry⟩

end V0090Cert
