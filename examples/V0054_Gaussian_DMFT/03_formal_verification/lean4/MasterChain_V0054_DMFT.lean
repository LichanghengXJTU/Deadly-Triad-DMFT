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
namespace V0054Cert
open DMFTFoundations

#check @V0054Cert.v0054_step01_fgf_and_rho_identity
#check @V0054Cert.v0054_step02_dirac_embedding_and_td_decomp
#check @V0054Cert.v0054_step03_multi_iteration_fourier_split
#check @V0054Cert.v0054_step04_gaussian_bilinear_expansion
#check @V0054Cert.v0054_step05_grouped_order_parameters
#check @V0054Cert.v0054_step06_macro_action_three_part_split
#check @V0054Cert.v0054_step07_causal_saddle_reduction
#check @V0054Cert.v0054_step08_dual_hst_and_langevin_grouping
#check @V0054Cert.v0054_step09_tilted_gaussian_and_wick_moments
#check @V0054Cert.v0054_step10_closed_macro_evolution_and_symmetry

theorem v0054_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega) (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp_cur : sumN S_cnt p_cur = 1)
    (hP_mu : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1),
      FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (∀ (N M B : ℕ)
    (P : Param3)
    (phi psi : ℕ → Vec)
    (w_R : Vec)
    (sb : ℕ → ℕ)
    (s s_next : ℕ)
    (gamma sig_pi sig_mu xi rho Delta R_act kc ka : ℝ)
    (theta_w_next theta_w_prev theta_pi_next theta_pi_prev theta_mu_next theta_mu_prev : ℝ)
    (cw cp kw kp sB : ℝ)
    (G : ℝ → ℝ → ℝ → ℝ)
    (hB_sq : sB * sB = (B : ℝ))
    (hkw : kw = sB * cw)
    (hkp : kp = sB * cp),
      (dirac_eval
        (Step02_wres N B cw kc rho Delta phi P.p_w sb theta_w_next theta_w_prev)
        (fun yw =>
          dirac_eval
            (Step02_pires M B cp ka sig_pi rho Delta R_act psi P.p_pi sb theta_pi_next theta_pi_prev)
            (fun ypi =>
              dirac_eval (Step02_mures theta_mu_next theta_mu_prev)
                (fun ymu => G yw ypi ymu)))
      = G
          (Step02_wres N B cw kc rho Delta phi P.p_w sb theta_w_next theta_w_prev)
          (Step02_pires M B cp ka sig_pi rho Delta R_act psi P.p_pi sb theta_pi_next theta_pi_prev)
          (Step02_mures theta_mu_next theta_mu_prev))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s) +
            gamma * dot N P.p_w (phi s_next)))
    ∧ (dot M (fun j => (ka * force_pi sig_pi rho Delta R_act) * P.p_pi j) (psi s) =
        (ka * rho * Delta * R_act / sig_pi ^ 2) * dot M P.p_pi (psi s))
    ∧ (cw * ((B : ℝ) *
          (kc * rho * Delta * proj_V N phi P.p_w s)) =
        kw * (sB * (kc * rho * Delta * proj_V N phi P.p_w s)))
    ∧ (cp * ((B : ℝ) *
          (ka * force_pi sig_pi rho Delta R_act * proj_V M psi P.p_pi s)) =
        kp * (sB *
          (ka * force_pi sig_pi rho Delta R_act * proj_V M psi P.p_pi s)))
    ∧ (proj_V M psi (fun j => P.p_mu j - P.p_pi j) s + sig_mu * xi =
        proj_V M psi P.p_mu s + sig_mu * xi - proj_V M psi P.p_pi s)) ∧
    (∀ (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ),
      sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n)) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n)) +
    sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu
        (phi n) (psi n) w_R (X_path n) (Xhat_path n)
        (aux_path n) (s_of n) (s_next_of n))) ∧
    (∀ (N M D K_dim : ℕ) (L_mat : Mat) (q : Vec)
    (KB : KernelBlocks)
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
    (kc Gw ka Gpi : ℕ → ℝ),
      (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (-(1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w
        - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu
        - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
      + (-(cw * Fw) * yD * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w
        - (cw * Fw) * ytau * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi
        - (cpi * Fpi) * ytau * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu
        - (cmu * Fmu) * ytau * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
      + (-(1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N KB.mat_pp Xhat.p_w Xhat.p_w
        - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi
        - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu
        - cw * cpi * (Fw * Fpi) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi
        - cw * cmu * (Fw * Fmu) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu
        - cpi * cmu * (Fpi * Fmu) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)) ∧
    (sumN B (fun b => (kc b * Gw b) ^ 2) =
      sumN B (fun b => (kc b) ^ 2 * (Gw b) ^ 2)) ∧
    (sumN B (fun b => (ka b * Gpi b) ^ 2) =
      sumN B (fun b => (ka b) ^ 2 * (Gpi b) ^ 2)) ∧
    (sumN B (fun b => (kc b * Gw b) * (ka b * Gpi b)) =
      sumN B (fun b => kc b * ka b * Gw b * Gpi b))) ∧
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
    (∀ (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3),
      let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
        -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
      S_collective_pair B_r OP0 L0 = 0 ∧
      S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
        -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w +
                LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu +
                LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi +
                LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi +
                LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu +
                LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu) -
        (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w +
                   kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi +
                   kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu +
                   2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi +
                   2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu +
                   2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)) ∧
    (∀ (N M : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param3),
      (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
        utau * ((-Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) /
        (Hdd * Htt - Hdt ^ 2)) ∧
    (dot3 N M Xhat
          { p_w := fun j => Xnext.p_w j - Xn.p_w j
            p_pi := fun j => Xnext.p_pi j - Xn.p_pi j
            p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
        - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
      dot3 N M Xhat
          { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j)
            p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j)
            p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) })) ∧
    (∀ {Omega : Type} (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi mD mtau s_t a_d b_d : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0),
      (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
    (B2.BSN_E.E_val (fun w =>
        (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 *
        (mtau + s_t * B2.BSN_Z1 w) ^ 2)
      = (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2)
        + 4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2)) ∧
    (∀ (D1 B1 : ℕ) (P1 A1 Q1 : Mat) (bbar1 : Vec) (i1 k1 : ℕ)
    (hB1 : 0 < B1) (hi1 : i1 < D1) (hk1 : k1 < D1)
    (hsymP1 : ∀ r s, r < D1 → s < D1 → P1 r s = P1 s r)
    (D2 : ℕ) (P2 A_dyn Sigma_step : Mat) (i2 k2 : ℕ)
    (hi2 : i2 < D2) (hk2 : k2 < D2)
    (hsymP2 : ∀ r s, r < D2 → s < D2 → P2 r s = P2 s r)
    (hsymS : ∀ r s, r < D2 → s < D2 → Sigma_step r s = Sigma_step s r)
    (S_cnt : ℕ) (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (i3 k3 : ℕ)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1)
    (Bbridge : ℕ) (c_start : Vec) (h_step : ℕ → Vec) (i4 j4 : ℕ),
      ((let B_r : ℝ := (B1 : ℝ)
      let R_mat : Mat := mat_mul D1 P1 (mat_trans A1)
      let APA : Mat := mat_mul D1 (mat_mul D1 A1 P1) (mat_trans A1)
      let bbT : Mat := mat_outer bbar1 bbar1
      let I_p_A : Mat := mat_add mat_id A1
      let D_eff : Mat := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
      (P1 i1 k1 + R_mat i1 k1 + mat_trans R_mat i1 k1 +
          (1 / B_r) * (Q1 i1 k1 - bbT i1 k1) +
          ((B_r - 1) / B_r) * APA i1 k1 =
        mat_mul D1 (mat_mul D1 I_p_A P1) (mat_trans I_p_A) i1 k1 +
          D_eff i1 k1) ∧
      (B1 = 1 →
        mat_mul D1 (mat_mul D1 I_p_A P1) (mat_trans I_p_A) i1 k1 +
            D_eff i1 k1 =
          P1 i1 k1 + mat_mul D1 P1 (mat_trans A1) i1 k1 +
            mat_mul D1 A1 P1 i1 k1 + Q1 i1 k1 - bbT i1 k1))
     ∧
     (let P_next : Mat :=
        mat_add (mat_mul D2 (mat_mul D2 A_dyn P2) (mat_trans A_dyn)) Sigma_step
      mat_trans P_next i2 k2 = P_next i2 k2)
     ∧
     (let cbar : ℕ → ℝ := fun r =>
        sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
      sumN S_cnt (fun s =>
          p0 s * (W0 s i3 k3 + mu0 s i3 * mu0 s k3) +
          p1 s * (W1 s i3 k3 + mu1 s i3 * mu1 s k3)) -
          cbar i3 * cbar k3 =
        sumN S_cnt (fun s =>
          p0 s * (W0 s i3 k3 + (mu0 s i3 - cbar i3) * (mu0 s k3 - cbar k3)) +
          p1 s * (W1 s i3 k3 + (mu1 s i3 - cbar i3) * (mu1 s k3 - cbar k3))))
     ∧
     (let C_B : Vec := acc_prefix Bbridge h_step
      (c_start i4 + C_B i4) * (c_start j4 + C_B j4) =
        c_start i4 * c_start j4 + c_start i4 * C_B j4 +
          C_B i4 * c_start j4 +
          sumN Bbridge (fun k =>
            acc_prefix k h_step i4 * h_step k j4 +
            h_step k i4 * acc_prefix k h_step j4 +
            h_step k i4 * h_step k j4)))) := by
  exact ⟨v0054_step01_fgf_and_rho_identity,
          v0054_step02_dirac_embedding_and_td_decomp,
          v0054_step03_multi_iteration_fourier_split,
          v0054_step04_gaussian_bilinear_expansion,
          v0054_step05_grouped_order_parameters,
          v0054_step06_macro_action_three_part_split,
          v0054_step07_causal_saddle_reduction,
          v0054_step08_dual_hst_and_langevin_grouping,
          v0054_step09_tilted_gaussian_and_wick_moments,
          v0054_step10_closed_macro_evolution_and_symmetry⟩

end V0054Cert
