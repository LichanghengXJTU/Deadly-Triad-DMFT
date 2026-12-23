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
namespace V0220Cert
open DMFTFoundations

#check @V0220Cert.v0220_step01_fgf_and_rho_identity
#check @V0220Cert.v0220_step02_dirac_embedding_and_td_decomp
#check @V0220Cert.v0220_step03_multi_iteration_fourier_split
#check @V0220Cert.v0220_step04_gaussian_bilinear_expansion
#check @V0220Cert.v0220_step05_grouped_order_parameters
#check @V0220Cert.v0220_step06_macro_action_three_part_split
#check @V0220Cert.v0220_step07_causal_saddle_reduction
#check @V0220Cert.v0220_step08_dual_hst_and_langevin_grouping
#check @V0220Cert.v0220_step09_tilted_gaussian_and_wick_moments
#check @V0220Cert.v0220_step10_closed_macro_evolution_and_symmetry

theorem v0220_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M : ℕ) (X_traj : Omega → ℕ → Param3)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (S_cnt : ℕ) (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (hp : sumN S_cnt p_cur = 1)
    (hrow : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1),
      FGF_Z E L N M X_traj zero_sources = ⟨(1 : ℝ), (0 : ℝ)⟩ ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (∀ (N M B : ℕ)
    (eta_w eta_pi eta_mu gamma lam sig_pi sig_mu : ℝ)
    (phi : ℕ → Vec)
    (p : Param3) (w_R : Vec)
    (s s_next : ℕ)
    (rho Delta R_act psi_s m_mu m_pi xi : ℝ)
    (force_w force_pi_vec : Vec)
    (hB : (0 : ℝ) < (B : ℝ))
    (hN : (0 : ℝ) < (N : ℝ))
    (hM : (0 : ℝ) < (M : ℝ))
    (hsig : sig_pi ≠ 0),
      dirac_eval
      (fun j => p.p_w j + (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * force_w j)
      (fun w' =>
        dirac_eval
          (fun j =>
            (1 - eta_pi * lam) * p.p_pi j
            + eta_pi * lam * p.p_mu j
            + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * force_pi_vec j)
          (fun thp' =>
            dirac_eval
              (fun j => eta_mu * p.p_pi j + (1 - eta_mu) * p.p_mu j)
              (fun thm' =>
                dot N (fun j => w' j - p.p_w j) (phi s)
                + dot M (fun j => thp' j - p.p_pi j) (phi s_next)
                + dot M (fun j => thm' j - p.p_mu j) (phi s))))
      =
    dot N
        (fun j =>
          (p.p_w j + (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * force_w j)
          - p.p_w j)
        (phi s)
      + dot M
        (fun j =>
          ((1 - eta_pi * lam) * p.p_pi j
            + eta_pi * lam * p.p_mu j
            + (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * force_pi_vec j)
          - p.p_pi j)
        (phi s_next)
      + dot M
        (fun j =>
          (eta_mu * p.p_pi j + (1 - eta_mu) * p.p_mu j)
          - p.p_mu j)
        (phi s)
    ∧
    proj_V N phi w_R s + gamma * proj_V N phi p.p_w s_next - proj_V N phi p.p_w s
      =
    (Real.sqrt (N : ℝ))⁻¹ *
      (dot N (fun j => w_R j - p.p_w j) (phi s)
        + gamma * dot N p.p_w (phi s_next))
    ∧
    Real.sqrt (B : ℝ) *
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
      =
    eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
    ∧
    (B : ℝ) * Real.sqrt (M : ℝ) *
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
      =
    eta_pi
    ∧
    force_pi sig_pi rho Delta R_act
      =
    rho * Delta * R_act * (1 / sig_pi ^ 2)
    ∧
    force_pi sig_pi rho Delta (m_mu + sig_mu * xi - m_pi) * psi_s
      =
    rho * Delta * ((m_mu - m_pi) + sig_mu * xi)
      * (1 / sig_pi) * (psi_s / sig_pi)) ∧
    (∀ (L N M B : ℕ) (gamma b_mu cw cpi cmu : ℝ)
    (phi psi : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param3)
    (aux_path : ℕ → AuxFieldsB)
    (s_of s_next_of : ℕ → ℕ → ℕ),
      sumN L (fun n =>
        S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
          (phi n) (psi n) w_R (X_path n) (X_path (n + 1))
          (Xhat_path n) (J_path n) (aux_path n) (s_of n) (s_next_of n))
      =
    sumN L (fun n =>
        S_kin_src_aux_step N M B b_mu (X_path n) (X_path (n + 1))
          (Xhat_path n) (J_path n) (aux_path n))
    + sumN L (fun n =>
        S_feature_linear_step N M B gamma cw cpi cmu
          (phi n) (psi n) w_R (X_path n) (Xhat_path n)
          (aux_path n) (s_of n) (s_next_of n))) ∧
    (∀ (D K_dim : ℕ) (L_mat : Mat) (q : Vec)
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i),
      (-(1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) ∧
    (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
      = S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (kcv Gwv kav Gpiv : ℕ → ℝ),
      (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (-(1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
      + (-(cw * Fw) * yD * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w - (cw * Fw) * ytau * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu
         - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi - (cpi * Fpi) * ytau * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi
         - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu - (cmu * Fmu) * ytau * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
      + (-(1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N KB.mat_pp Xhat.p_w Xhat.p_w - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu
         - cw * cpi * (Fw * Fpi) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi - cw * cmu * (Fw * Fmu) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu - cpi * cmu * (Fpi * Fmu) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu))
    ∧ sumN B (fun b => (kcv b * Gwv b) ^ 2) =
        sumN B (fun b => kcv b ^ 2 * Gwv b ^ 2)
    ∧ sumN B (fun b => (kav b * Gpiv b) ^ 2) =
        sumN B (fun b => kav b ^ 2 * Gpiv b ^ 2)
    ∧ sumN B (fun b => (kcv b * Gwv b) * (kav b * Gpiv b)) =
        sumN B (fun b => kcv b * kav b * Gwv b * Gpiv b)
    ∧ sumN B (fun b => (kcv b * Gwv b + kav b * Gpiv b) ^ 2) =
        sumN B (fun b => kcv b ^ 2 * Gwv b ^ 2 + 2 * (kcv b * kav b * Gwv b * Gpiv b) + kav b ^ 2 * Gpiv b ^ 2)) ∧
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
    (∀ (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (N M : ℕ) (Xn Xnext Xhat Drift xi_step : Param3),
      let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) ∧
      (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
      (dot3 N M Xhat
          { p_w := fun j => Xnext.p_w j - Xn.p_w j,
            p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
            p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
        - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
        dot3 N M Xhat
          { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
            p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
            p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) })) ∧
    (∀ {Omega : Type} (B2 : BiStdNormal Omega)
    (sig_pi sig_mu tau xi : ℝ)
    (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    (mD mtau s_t a_d b_d : ℝ),
      let h := 2 * sig_mu ^ 2 - sig_pi ^ 2
    let D_rv : Omega → ℝ := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
    let T_rv : Omega → ℝ := fun w => mtau + s_t * B2.BSN_Z1 w
    let vD := a_d ^ 2 + b_d ^ 2
    let vT := s_t ^ 2
    let cDT := a_d * s_t
    (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -(h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + tau ^ 2 / h)
      ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2)
        = (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2)
      ∧
    (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2 = 34 / 25 ∧
      (2 * (1 : ℝ) ^ 2 - (4 / 5 : ℝ) ^ 2) / 2 = 17 / 25)) ∧
    (∀ (D Bbatch S_cnt : ℕ)
    (P A Q1 A_dyn Sigma_step : Mat)
    (bbar : Vec)
    (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec)
    (i k j : ℕ)
    (hB : 0 < Bbatch)
    (hi : i < D) (hk : k < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1),
      (let B_r : ℝ := (Bbatch : ℝ)
     let R_mat : Mat := mat_mul D P (mat_trans A)
     let APA : Mat := mat_mul D (mat_mul D A P) (mat_trans A)
     let bbT : Mat := mat_outer bbar bbar
     let I_p_A : Mat := mat_add mat_id A
     let D_eff : Mat := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s)
     (P i k + R_mat i k + mat_trans R_mat i k
        + (1 / B_r) * (Q1 i k - bbT i k)
        + ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
     (Bbatch = 1 →
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
        P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k
          + Q1 i k - bbT i k)) ∧
    (let P_next : Mat :=
        mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step
     mat_trans P_next i k = P_next i k) ∧
    (let cbar : Vec := fun r =>
        sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r)
     sumN S_cnt (fun s =>
         p0 s * (W0 s i k + mu0 s i * mu0 s k) +
         p1 s * (W1 s i k + mu1 s i * mu1 s k))
       - cbar i * cbar k =
     sumN S_cnt (fun s =>
         p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
         p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) ∧
    (let C_B : Vec := acc_prefix Bbatch h_step
     (c_start i + C_B i) * (c_start j + C_B j) =
       c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
       sumN Bbatch (fun k' =>
         acc_prefix k' h_step i * h_step k' j +
         h_step k' i * acc_prefix k' h_step j +
         h_step k' i * h_step k' j))) := by
  exact ⟨v0220_step01_fgf_and_rho_identity,
          v0220_step02_dirac_embedding_and_td_decomp,
          v0220_step03_multi_iteration_fourier_split,
          v0220_step04_gaussian_bilinear_expansion,
          v0220_step05_grouped_order_parameters,
          v0220_step06_macro_action_three_part_split,
          v0220_step07_causal_saddle_reduction,
          v0220_step08_dual_hst_and_langevin_grouping,
          v0220_step09_tilted_gaussian_and_wick_moments,
          v0220_step10_closed_macro_evolution_and_symmetry⟩

end V0220Cert
