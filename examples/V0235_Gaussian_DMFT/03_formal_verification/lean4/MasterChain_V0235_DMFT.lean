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
namespace V0235Cert
open DMFTFoundations

#check @V0235Cert.v0235_step01_fgf_and_rho_identity
#check @V0235Cert.v0235_step02_dirac_embedding_and_td_decomp
#check @V0235Cert.v0235_step03_multi_iteration_fourier_split
#check @V0235Cert.v0235_step04_gaussian_bilinear_expansion
#check @V0235Cert.v0235_step05_grouped_order_parameters
#check @V0235Cert.v0235_step06_macro_action_three_part_split
#check @V0235Cert.v0235_step07_causal_saddle_reduction
#check @V0235Cert.v0235_step08_dual_hst_and_langevin_grouping
#check @V0235Cert.v0235_step09_tilted_gaussian_and_wick_moments
#check @V0235Cert.v0235_step10_closed_macro_evolution_and_symmetry

theorem v0235_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega) (L N M D4 S_cnt : ℕ)
    (X_traj : Omega → ℕ → Param4)
    (p_cur : ℕ → ℝ) (P_mu : ℕ → ℕ → ℝ)
    (m_pi m_mu sig_pi sig_mu xi : ℝ)
    (hspi : 0 < sig_pi) (hsmu : 0 < sig_mu)
    (hp : sumN S_cnt p_cur = 1)
    (hP : ∀ s, s < S_cnt → sumN S_cnt (P_mu s) = 1),
      FGF_Z4 E L N M D4 X_traj zero_sources4 = ({ re_part := 1, im_part := 0 } : ComplexVal) ∧
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi ∧
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = 1) ∧
    (∀ (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi : ℝ) (hsigpi : 0 < sig_pi)
    (eta_w eta_pi eta_f : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R theta_mu theta_pi : Vec)
    (s s_next s2 j : ℕ)
    (rho fetaS Delta R_act iNext fetaP b_mu b_pi : ℝ)
    (H : ℕ → ℕ → ℕ → ℝ),
      (dirac_eval s (fun x => dirac_eval s_next
      (fun y => dirac_eval s2 (fun z => H x y z))) = H s s_next s2) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (step02_tau_constraint M b_mu b_pi theta_mu theta_pi (psi s)
      (step02_tau_target M b_mu b_pi theta_mu theta_pi (psi s)) = 0) ∧
    (step02_Fw B N eta_w rho fetaS Delta (phi s) j =
      eta_w * rho * fetaS * Delta * (phi s j) /
        ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (step02_Fpi B M eta_pi sig_pi rho Delta R_act (psi s) j =
      eta_pi * rho * Delta * R_act * (psi s j) /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    (step02_Feta B M eta_f iNext gamma rho fetaS fetaP (psi s_next) j =
      eta_f * (iNext + gamma * rho * fetaS - fetaP) * (psi s_next j) /
        ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (((step02_kw B N eta_w) / Real.sqrt (B : ℝ)) * rho * fetaS * Delta * (phi s j) =
      step02_Fw B N eta_w rho fetaS Delta (phi s) j) ∧
    (((step02_k_pi B M eta_pi) / Real.sqrt (B : ℝ)) *
        force_pi sig_pi rho Delta R_act * (psi s j) =
      step02_Fpi B M eta_pi sig_pi rho Delta R_act (psi s) j) ∧
    (((step02_k_eta B M eta_f) / Real.sqrt (B : ℝ)) *
        (iNext + gamma * rho * fetaS - fetaP) * (psi s_next j) =
      step02_Feta B M eta_f iNext gamma rho fetaS fetaP (psi s_next) j)) ∧
    (∀ (L N M D4 B : ℕ) (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ)
  (phi psi feat4 : ℕ → ℕ → Vec) (w_R : Vec) (X_path Xhat_path J_path : ℕ → Param4) (aux_path : ℕ → AuxFieldsB)
  (F4_path fl4_path fhat4_path : ℕ → ℕ → ℝ) (s_of s_next_of s4_of : ℕ → ℕ → ℕ),
      sumN L (fun n => S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (F4_path n) (fl4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n)) =
  sumN L (fun n => S_kin_4sec_step N M D4 B b_mu b_aux4 (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n) (aux_path n) (fl4_path n) (fhat4_path n)) +
  sumN L (fun n => S_feature_4sec_step N M D4 B gamma cw cpi cmu c4 (phi n) (psi n) (feat4 n) w_R (X_path n) (Xhat_path n) (aux_path n) (F4_path n) (fhat4_path n) (s_of n) (s_next_of n) (s4_of n))) ∧
    (∀ (D K_dim : ℕ) (L_mat : Mat) (q : Vec)
    (N M : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (hsym_pp : ∀ i j, i < N → j < N → KB.mat_pp i j = KB.mat_pp j i)
    (hsym_ss : ∀ i j, i < M → j < M → KB.mat_ss i j = KB.mat_ss j i),
      (-(1 / 2) *
        sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
      -(1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) ∧
    (S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (kc ka Gw Gpi : ℕ → ℝ)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : ℝ)
    (hsp2 : sig_pi2 ≠ 0),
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
       - cpi * cmu * (Fpi * Fmu) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu))
    ∧ (sumN B (fun b => (kc b * Gw b) ^ 2) = sumN B (fun b => kc b ^ 2 * Gw b ^ 2))
    ∧ (sumN B (fun b => (ka b * Gpi b) ^ 2) = sumN B (fun b => ka b ^ 2 * Gpi b ^ 2))
    ∧ (let eps_f := (i_sp - f_sp) + gamma * rho * f_s;
       let h_w := eta_w * kc_v * rho * delta;
       let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act;
       let h_eta := eta_f * eps_f;
       (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
       (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)) ∧
       (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)))) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : ℝ) (w_R : Vec) (X Xhat : Param3)
  (yD ytau Fw Fpi Fmu : ℕ → ℝ) (OP : CollectiveOP) (L : ConjugateOP) (hB : 0 < B),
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
    (w_R : Vec) (X Xhat : Param3)
    (S : ℕ) (alpha inv_N : ℝ) (Phi : Mat) (proj_c : Vec) (s : ℕ)
    (halpha : alpha ^ 2 = inv_N),
      S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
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
                 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) ∧
    alpha * sumN N (fun j => Phi s j * Step07_projected_vector N S alpha Phi proj_c j) =
      dot S (fun t => gram_from_Phi N inv_N Phi s t) proj_c) ∧
    (∀ (N M D4 : ℕ)
    (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param4),
      let detH := Hdd * Htt - Hdt ^ 2
    let aD := (Htt * uD - Hdt * utau) / detH
    let atau := (-Hdt * uD + Hdd * utau) / detH
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) ∧
      (-(1 / 2) * (uD * aD + utau * atau) =
          -(1 / (2 * detH)) *
            (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
      (dot4 N M D4 Xhat
          { p4_w := fun j => Xnext.p4_w j - Xn.p4_w j,
            p4_pi := fun j => Xnext.p4_pi j - Xn.p4_pi j,
            p4_mu := fun j => Xnext.p4_mu j - Xn.p4_mu j,
            p4_aux := fun j => Xnext.p4_aux j - Xn.p4_aux j }
        - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
      dot4 N M D4 Xhat
          { p4_w := fun j =>
              Xnext.p4_w j - (Xn.p4_w j + Drift.p4_w j + xi_step.p4_w j),
            p4_pi := fun j =>
              Xnext.p4_pi j - (Xn.p4_pi j + Drift.p4_pi j + xi_step.p4_pi j),
            p4_mu := fun j =>
              Xnext.p4_mu j - (Xn.p4_mu j + Drift.p4_mu j + xi_step.p4_mu j),
            p4_aux := fun j =>
              Xnext.p4_aux j - (Xn.p4_aux j + Drift.p4_aux j + xi_step.p4_aux j) })) ∧
    (∀ (sig_pi sig_mu tau xi : ℝ) (hspi : sig_pi ≠ 0)
    (hh : 2 * sig_mu ^ 2 - sig_pi ^ 2 ≠ 0)
    {Omega : Type} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ),
      (-(xi ^ 2) / 2 + 2 * (-((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2)
        = -((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
             (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
           + tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) ∧
    (let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w;
     let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w;
     let vD := a_d ^ 2 + b_d ^ 2;
     let vT := s_t ^ 2;
     let cDT := a_d * s_t;
     B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
       (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2)) ∧
    (∀ (D B S_cnt : ℕ) (P A Q1 A_dyn Sigma_step : Mat) (bbar : Vec)
    (p0 p1 : Vec) (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec)
    (i k j : ℕ)
    (hB : 0 < B) (hi : i < D) (hk : k < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1),
      (let B_r := (B : ℝ);
     let R_mat := mat_mul D P (mat_trans A);
     let APA := mat_mul D (mat_mul D A P) (mat_trans A);
     let bbT := mat_outer bbar bbar;
     let I_p_A := mat_add mat_id A;
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
     (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) +
          ((B_r - 1) / B_r) * APA i k =
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
      (B = 1 →
        mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
          P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) ∧
    (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step;
     mat_trans P_next i k = P_next i k) ∧
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
     sumN S_cnt (fun s =>
         p0 s * (W0 s i k + mu0 s i * mu0 s k) +
           p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
         cbar i * cbar k =
       sumN S_cnt (fun s =>
         p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
           p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) ∧
    (let C_B := acc_prefix B h_step;
     (c_start i + C_B i) * (c_start j + C_B j) =
       c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
         sumN B (fun k =>
           acc_prefix k h_step i * h_step k j +
             h_step k i * acc_prefix k h_step j +
             h_step k i * h_step k j))) := by
  exact ⟨v0235_step01_fgf_and_rho_identity,
          v0235_step02_dirac_embedding_and_td_decomp,
          v0235_step03_multi_iteration_fourier_split,
          v0235_step04_gaussian_bilinear_expansion,
          v0235_step05_grouped_order_parameters,
          v0235_step06_macro_action_three_part_split,
          v0235_step07_causal_saddle_reduction,
          v0235_step08_dual_hst_and_langevin_grouping,
          v0235_step09_tilted_gaussian_and_wick_moments,
          v0235_step10_closed_macro_evolution_and_symmetry⟩

end V0235Cert
