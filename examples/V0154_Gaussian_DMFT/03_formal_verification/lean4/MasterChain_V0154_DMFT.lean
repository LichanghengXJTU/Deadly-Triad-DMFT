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
namespace V0154Cert
open DMFTFoundations

#check @V0154Cert.v0154_step01_fgf_and_rho_identity
#check @V0154Cert.v0154_step02_dirac_embedding_and_td_decomp
#check @V0154Cert.v0154_step03_multi_iteration_fourier_split
#check @V0154Cert.v0154_step04_gaussian_bilinear_expansion
#check @V0154Cert.v0154_step05_grouped_order_parameters
#check @V0154Cert.v0154_step06_macro_action_three_part_split
#check @V0154Cert.v0154_step07_causal_saddle_reduction
#check @V0154Cert.v0154_step08_dual_hst_and_langevin_grouping
#check @V0154Cert.v0154_step09_tilted_gaussian_and_wick_moments
#check @V0154Cert.v0154_step10_closed_macro_evolution_and_symmetry

theorem v0154_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega) (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1),
      FGF_Z E L N M X_traj zero_sources = (⟨1, 0⟩ : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (∀ {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B n : ℕ)
    (gamma eta_w eta_pi eta_mu b_mu sig_pi rho Delta R_act k0 phi_s psi_a : ℝ)
    (h_sig_pi : sig_pi ≠ 0)
    (P : Param3) (w_R : Vec) (phi : ℕ → Vec) (psi_s : Vec)
    (s s_next : ℕ),
      (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
        G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next -
          proj_V N phi P.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s) +
            gamma * dot N P.p_w (phi s_next))) ∧
    (((Real.sqrt (M : ℝ))⁻¹ * dot M P.p_mu psi_s +
            (1 - eta_mu) ^ n * b_mu) -
          ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p_pi psi_s) =
        (1 - eta_mu) ^ n * b_mu +
          (Real.sqrt (M : ℝ))⁻¹ *
            dot M (fun j => P.p_mu j - P.p_pi j) psi_s) ∧
    (Step02_Fpi sig_pi rho Delta R_act psi_a * sig_pi ^ 2 +
          Step02_cw eta_w B N * (B : ℝ) * Step02_Fw k0 rho Delta phi_s +
          Step02_cpi eta_pi B M * (B : ℝ) *
            Step02_Fpi sig_pi rho Delta R_act psi_a =
        rho * Delta * R_act * psi_a +
          Real.sqrt (B : ℝ) * Step02_kw eta_w B N *
            Step02_Fw k0 rho Delta phi_s +
          Real.sqrt (B : ℝ) * Step02_kpi eta_pi B M *
            Step02_Fpi sig_pi rho Delta R_act psi_a)) ∧
    (∀ (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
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
          (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n)) +
    sumN L
      (fun n =>
        S_feature_linear_step N M B gamma cw cpi cmu
          (phi n) (psi n) w_R
          (X_path n) (Xhat_path n) (aux_path n)
          (s_of n) (s_next_of n))) ∧
    (∀ (D K_dim N M : ℕ)
    (L_mat : Mat) (q : Vec)
    (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i),
      ( -(1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
        = -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q ) ∧
    ( S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
        = S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat )) ∧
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
      sumN B (fun b => kc b ^ 2 * Gw b ^ 2)) ∧
    (sumN B (fun b => (ka b * Gpi b) ^ 2) =
      sumN B (fun b => ka b ^ 2 * Gpi b ^ 2)) ∧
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
  (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ) (w_R : Vec) (X Xhat : Param3),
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
    (∀ (N M : ℕ)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param3),
      let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j,
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j } -
      dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
      dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) })) ∧
    (∀ (sig_pi sig_mu tau xi : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    {Omega : Type} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ),
      (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
      = -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
    (B2.BSN_E.E_val (fun w =>
        (mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w) ^ 2 *
          (mtau + s_t * B2.BSN_Z1 w) ^ 2)
      = (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2)
        + 4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2)) ∧
    (∀ (D Bbatch S_cnt Bbr : ℕ)
      (P A Q1 A_dyn Sigma_step : Mat)
      (bbar c_start : Vec)
      (i k i37 j37 : ℕ),
      0 < Bbatch →
      i < D →
      k < D →
      (∀ r s, r < D → s < D → P r s = P s r) →
      (∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r) →
      ∀ (p0 p1 : Vec)
        (mu0 mu1 : ℕ → Vec)
        (W0 W1 : ℕ → Mat),
        sumN S_cnt (fun s => p0 s + p1 s) = 1 →
        ∀ (h_step : ℕ → Vec),
          (P i k
            + mat_mul D P (mat_trans A) i k
            + mat_trans (mat_mul D P (mat_trans A)) i k
            + (1 / (Bbatch : ℝ)) * (Q1 i k - mat_outer bbar bbar i k)
            + (((Bbatch : ℝ) - 1) / (Bbatch : ℝ)) *
                mat_mul D (mat_mul D A P) (mat_trans A) i k
            =
            mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k
              + (1 / (Bbatch : ℝ)) *
                  (Q1 i k - mat_outer bbar bbar i k - mat_mul D (mat_mul D A P) (mat_trans A) i k))
          ∧
          (Bbatch = 1 →
            mat_mul D (mat_mul D (mat_add mat_id A) P) (mat_trans (mat_add mat_id A)) i k
              + (1 / (Bbatch : ℝ)) *
                  (Q1 i k - mat_outer bbar bbar i k - mat_mul D (mat_mul D A P) (mat_trans A) i k)
            =
            P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - mat_outer bbar bbar i k)
          ∧
          (mat_trans (mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step) i k
           =
           mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step i k)
          ∧
          (sumN S_cnt (fun s =>
               p0 s * (W0 s i k + mu0 s i * mu0 s k)
               + p1 s * (W1 s i k + mu1 s i * mu1 s k))
           -
           (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) i *
           (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) k
           =
           sumN S_cnt (fun s =>
             p0 s * (W0 s i k
               + (mu0 s i - (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) i)
                   * (mu0 s k - (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) k))
             + p1 s * (W1 s i k
               + (mu1 s i - (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) i)
                   * (mu1 s k - (fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)) k))))
          ∧
          ((c_start i37 + acc_prefix Bbr h_step i37) * (c_start j37 + acc_prefix Bbr h_step j37)
           =
           c_start i37 * c_start j37
             + c_start i37 * acc_prefix Bbr h_step j37
             + acc_prefix Bbr h_step i37 * c_start j37
             + sumN Bbr (fun k37 =>
                 acc_prefix k37 h_step i37 * h_step k37 j37
                 + h_step k37 i37 * acc_prefix k37 h_step j37
                 + h_step k37 i37 * h_step k37 j37))) := by
  exact ⟨v0154_step01_fgf_and_rho_identity,
          v0154_step02_dirac_embedding_and_td_decomp,
          v0154_step03_multi_iteration_fourier_split,
          v0154_step04_gaussian_bilinear_expansion,
          v0154_step05_grouped_order_parameters,
          v0154_step06_macro_action_three_part_split,
          v0154_step07_causal_saddle_reduction,
          v0154_step08_dual_hst_and_langevin_grouping,
          v0154_step09_tilted_gaussian_and_wick_moments,
          v0154_step10_closed_macro_evolution_and_symmetry⟩

end V0154Cert
