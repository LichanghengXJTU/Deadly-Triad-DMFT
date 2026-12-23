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
namespace V0199Cert
open DMFTFoundations

#check @V0199Cert.v0199_step01_fgf_and_rho_identity
#check @V0199Cert.v0199_step02_dirac_embedding_and_td_decomp
#check @V0199Cert.v0199_step03_multi_iteration_fourier_split
#check @V0199Cert.v0199_step04_gaussian_bilinear_expansion
#check @V0199Cert.v0199_step05_grouped_order_parameters
#check @V0199Cert.v0199_step06_macro_action_three_part_split
#check @V0199Cert.v0199_step07_causal_saddle_reduction
#check @V0199Cert.v0199_step08_dual_hst_and_langevin_grouping
#check @V0199Cert.v0199_step09_tilted_gaussian_and_wick_moments
#check @V0199Cert.v0199_step10_closed_macro_evolution_and_symmetry

theorem v0199_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega) (L N M S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1),
      FGF_Z E L N M X_traj zero_sources = ⟨1, 0⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (∀ (N M B : ℕ)
    (gamma sig_pi : ℝ)
    (h_sigpi : sig_pi ≠ 0)
    (P : Param3)
    (w_R : Vec) (phi : ℕ → Vec) (s s_next : ℕ)
    (u1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (H : ℕ → ℕ → ℕ → ℝ)
    (eta_mu rho Delta R_act psiVal C_pi theta_pi theta_mu : ℝ)
    (rho_b Delta_b R_b psi_b : ℕ → ℝ),
      (dirac_eval u1
      (fun y1 => dirac_eval (t2 y1)
        (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => H y1 y2 y3)))
      = H u1 (t2 u1) (t3 u1 (t2 u1)))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s) + gamma * dot N P.p_w (phi s_next)))
    ∧ (force_pi sig_pi rho Delta R_act =
        (rho * Delta * R_act / sig_pi) / sig_pi)
    ∧ (C_pi * force_pi sig_pi rho Delta R_act * psiVal =
        (C_pi * rho * Delta * R_act * psiVal) / (sig_pi ^ 2))
    ∧ (dot M (fun j => P.p_pi j + P.p_mu j) P.p_w =
        dot M P.p_pi P.p_w + dot M P.p_mu P.p_w)
    ∧ (sumN B (fun b => C_pi * (force_pi sig_pi (rho_b b) (Delta_b b) (R_b b) * psi_b b)) =
        C_pi * sumN B (fun b => force_pi sig_pi (rho_b b) (Delta_b b) (R_b b) * psi_b b))
    ∧ (eta_mu * (theta_pi - theta_mu) = eta_mu * theta_pi - eta_mu * theta_mu)) ∧
    (∀ (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ),
      sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (aux_path n) (s_of n) (s_next_of n)) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
        (Xhat_path n) (J_path n) (aux_path n)) +
    sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu (phi n) (psi n) w_R
        (X_path n) (Xhat_path n) (aux_path n) (s_of n) (s_next_of n))) ∧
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
  (kc_v ka_v : ℕ → ℝ) (Gw Gpi : ℕ → ℝ)
  (Cww Cwp Cpp : ℝ),
      (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    Step05_grouped_order_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) ∧
  (sumN B (fun b => (kc_v b * Gw b) ^ 2) =
    sumN B (fun b => kc_v b ^ 2 * Gw b ^ 2)) ∧
  (sumN B (fun b => (ka_v b * Gpi b) ^ 2) =
    sumN B (fun b => ka_v b ^ 2 * Gpi b ^ 2)) ∧
  (sumN B (fun b => (kc_v b * Gw b) * (ka_v b * Gpi b)) =
    sumN B (fun b => kc_v b * ka_v b * (Gw b * Gpi b))) ∧
  (sumN B (fun b => Cww * (kc_v b * Gw b) ^ 2
        + 2 * Cwp * ((kc_v b * Gw b) * (ka_v b * Gpi b))
        + Cpp * (ka_v b * Gpi b) ^ 2) =
    sumN B (fun b => Cww * (kc_v b ^ 2 * Gw b ^ 2)
        + 2 * Cwp * ((kc_v b * ka_v b) * (Gw b * Gpi b))
        + Cpp * (ka_v b ^ 2 * Gpi b ^ 2)))) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP) (hB : 0 < B),
      let B_r := (B : ℝ); let cw := kw / Real.sqrt B_r;
    let cpi := kpi / Real.sqrt B_r; let cmu := kmu / Real.sqrt B_r;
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
      S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b)
        cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) ∧
    (∀ (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3),
      S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) ∧
    (∀ (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3)
    (Hdd Hdt Htt uD utau : ℝ) (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0),
      (let detH := Hdd * Htt - Hdt ^ 2
     let aD := (Htt * uD - Hdt * utau) / detH
     let atau := (-Hdt * uD + Hdd * utau) / detH
     (Hdd * uD * aD + Hdt * (uD * atau + utau * aD) + Htt * utau * atau =
        uD * uD + utau * utau) ∧
     (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) ∧
    (dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j,
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
      - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
     dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) })) ∧
    (∀ (sig_pi sig_mu tau xi : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    {Omega : Type} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ),
      let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
    let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w
    let vD := a_d ^ 2 + b_d ^ 2
    let vT := s_t ^ 2
    let cDT := a_d * s_t
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
        -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
        (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2)) ∧
    (∀ (D B S_cnt : ℕ) (P A Q1 Sigma_step : Mat) (bbar : Vec)
    (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (A_dyn : Mat) (c_start : Vec) (h_step : ℕ → Vec) (i k : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1),
      let B_r : ℝ := (B : ℝ);
    let R_mat : Mat := mat_mul D P (mat_trans A);
    let APA : Mat := mat_mul D (mat_mul D A P) (mat_trans A);
    let bbT : Mat := mat_outer bbar bbar;
    let I_p_A : Mat := mat_add mat_id A;
    let D_eff : Mat := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
    let P_next_lyap : Mat := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step;
    let cbar : Vec := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
    let C_B : Vec := acc_prefix B h_step;
    (
      (
        (P i k + R_mat i k + mat_trans R_mat i k +
            (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
          mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k)
        ∧
        (B = 1 →
          mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
            P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)
      )
      ∧
      (mat_trans P_next_lyap i k = P_next_lyap i k)
      ∧
      (sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) +
          p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
        sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
          p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))))
      ∧
      ((c_start i + C_B i) * (c_start k + C_B k) =
        c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
          sumN B (fun j => acc_prefix j h_step i * h_step j k +
            h_step j i * acc_prefix j h_step k + h_step j i * h_step j k))
    )) := by
  exact ⟨v0199_step01_fgf_and_rho_identity,
          v0199_step02_dirac_embedding_and_td_decomp,
          v0199_step03_multi_iteration_fourier_split,
          v0199_step04_gaussian_bilinear_expansion,
          v0199_step05_grouped_order_parameters,
          v0199_step06_macro_action_three_part_split,
          v0199_step07_causal_saddle_reduction,
          v0199_step08_dual_hst_and_langevin_grouping,
          v0199_step09_tilted_gaussian_and_wick_moments,
          v0199_step10_closed_macro_evolution_and_symmetry⟩

end V0199Cert
