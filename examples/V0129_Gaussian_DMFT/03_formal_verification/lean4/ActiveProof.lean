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
namespace V0129Cert
open DMFTFoundations

#check @V0129Cert.v0129_step01_fgf_and_rho_identity
#check @V0129Cert.v0129_step02_dirac_embedding_and_td_decomp
#check @V0129Cert.v0129_step03_multi_iteration_fourier_split
#check @V0129Cert.v0129_step04_gaussian_bilinear_expansion
#check @V0129Cert.v0129_step05_grouped_order_parameters
#check @V0129Cert.v0129_step06_macro_action_three_part_split
#check @V0129Cert.v0129_step07_causal_saddle_reduction
#check @V0129Cert.v0129_step08_dual_hst_and_langevin_grouping
#check @V0129Cert.v0129_step09_tilted_gaussian_and_wick_moments
#check @V0129Cert.v0129_step10_closed_macro_evolution_and_symmetry

theorem v0129_complete_dmft_derivation_certified :
    (∀ {Omega : Type} (E : NormExpectation Omega)
    (L N M D4 : ℕ) (X_traj : Omega → ℕ → Param4)
    (m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (S_cnt : ℕ) (p_cur : Vec) (P_pi P_mu0 : ℕ → ℕ → ℝ)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    (hpi : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_pi s sp) = 1)
    (hmu0 : ∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mu0 s sp) = 1)
    (hp : sumN S_cnt p_cur = 1),
      (FGF_Z4 E L N M D4 X_traj zero_sources4 = ⟨1, 0⟩) ∧
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
     let pi_val := gauss_pdf m_pi sig_pi a
     let mu_val := mu_mix_pdf (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a
     let rho_val := rho_mix_from_densities (1 / 4) m_pi m_mu0 sig_pi sig_mu0 a
     rho_val = rho_mix_rational (1 / 4) L_ratio ∧
     (0 < rho_val ∧ rho_val ≤ 1 / (1 - (1 / 4))) ∧
     ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
     (mu_val * rho_val = pi_val ∧
      mu_val * (rho_val ^ 2) ≤ (1 / (1 - (1 / 4))) * pi_val)) ∧
    ((∀ s, s < S_cnt → sumN S_cnt (fun sp => P_mix_kernel (1 / 4) P_pi P_mu0 s sp) = 1) ∧
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mix_kernel (1 / 4) P_pi P_mu0 s sp)) = 1)) ∧
    (∀ (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi eta_f : ℝ)
    (P : Param4)
    (w_R : Vec)
    (phi psi : ℕ → Vec)
    (s sp : ℕ)
    (K : ℝ → ℝ → ℝ → ℝ)
    (Delta Ract rho kappa idyn : ℕ → ℝ)
    (state nextState : ℕ → ℕ)
    (j : ℕ)
    (r_nb : ℝ),
      (dirac_eval
        ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s))
        (fun mpi =>
          dirac_eval
            ((3 : ℝ) / 10 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s))
            (fun mmu =>
              dirac_eval (mmu - mpi) (fun tau => K mpi mmu tau))) =
      K
        ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s))
        ((3 : ℝ) / 10 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s))
        (((3 : ℝ) / 10 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s)) -
          ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s)))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w sp - proj_V N phi P.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun k => w_R k - P.p4_w k) (phi s) +
          gamma * dot N P.p4_w (phi sp))) ∧
    (r_nb + gamma * proj_V N phi P.p4_w sp - proj_V N phi P.p4_w s =
      r_nb + gamma * ((Real.sqrt (N : ℝ))⁻¹ * dot N P.p4_w (phi sp)) -
        ((Real.sqrt (N : ℝ))⁻¹ * dot N P.p4_w (phi s))) ∧
    ((((3 : ℝ) / 10 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s)) -
        ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s))) =
      (3 : ℝ) / 10 +
        (Real.sqrt (M : ℝ))⁻¹ *
          dot M (fun k => P.p4_mu k - P.p4_pi k) (psi s)) ∧
    (sumN B
        (fun b =>
          (eta_w * (B : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
            ((1 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (state b))) *
              rho b * Delta b * phi (state b) j)) =
      (eta_w * (B : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
        sumN B
          (fun b =>
            ((1 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (state b))) *
              rho b * Delta b * phi (state b) j))) ∧
    (sumN B
        (fun b =>
          (eta_pi * (B : ℝ)⁻¹ * (Real.sqrt (M : ℝ))⁻¹) *
            (kappa b * force_pi sig_pi (rho b) (Delta b) (Ract b) *
              psi (state b) j)) =
      (eta_pi * (B : ℝ)⁻¹ * (Real.sqrt (M : ℝ))⁻¹) *
        sumN B
          (fun b =>
            kappa b * (rho b * Delta b * Ract b / (sig_pi ^ 2)) *
              psi (state b) j)) ∧
    (sumN B
        (fun b =>
          (eta_f * (B : ℝ)⁻¹ * (Real.sqrt (M : ℝ))⁻¹) *
            ((idyn b -
                (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (nextState b))) +
                gamma * rho b *
                  (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (state b)))) *
              psi (nextState b) j)) =
      (eta_f * (B : ℝ)⁻¹ * (Real.sqrt (M : ℝ))⁻¹) *
        sumN B
          (fun b =>
            (idyn b - 1 -
                (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (nextState b)) +
                gamma * rho b +
                gamma * rho b *
                  ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (state b)))) *
              psi (nextState b) j))) ∧
    (∀ (L N M D4 B : ℕ) (gamma b_mu b_aux4 cw cpi cmu c4 : ℝ)
    (phi psi feat4 : ℕ → ℕ → Vec) (w_R : Vec)
    (X_path Xhat_path J_path : ℕ → Param4)
    (aux_path : ℕ → AuxFieldsB)
    (F4_path fl4_path fhat4_path : ℕ → ℕ → ℝ)
    (s_of s_next_of s4_of : ℕ → ℕ → ℕ),
      sumN L (fun n =>
      S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (aux_path n) (F4_path n) (fl4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n)) =
    sumN L (fun n =>
      S_kin_4sec_step N M D4 B b_mu b_aux4
        (X_path n) (X_path (n + 1)) (Xhat_path n) (J_path n)
        (aux_path n) (fl4_path n) (fhat4_path n)) +
    sumN L (fun n =>
      S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (Xhat_path n) (aux_path n)
        (F4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n))) ∧
    (∀ (D K_dim N M : ℕ) (L_mat : Mat) (q : Vec)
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
    (kc Gw ka Gpi : ℕ → ℝ)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma38 : ℝ)
    (hsp2 : sig_pi2 ≠ 0),
      (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (-(1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
    + (-(cw * Fw) * yD * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w - (cw * Fw) * ytau * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu
       - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi - (cpi * Fpi) * ytau * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi
       - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu - (cmu * Fmu) * ytau * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
    + (-(1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N KB.mat_pp Xhat.p_w Xhat.p_w - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu
       - cw * cpi * (Fw * Fpi) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi - cw * cmu * (Fw * Fmu) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu - cpi * cmu * (Fpi * Fmu) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu))
    ∧ (sumN B (fun b => (kc b * Gw b) ^ 2) =
        sumN B (fun b => kc b ^ 2 * Gw b ^ 2))
    ∧ (sumN B (fun b => (ka b * Gpi b) ^ 2) =
        sumN B (fun b => ka b ^ 2 * Gpi b ^ 2))
    ∧ (let eps_f := (i_sp - f_sp) + gamma38 * rho * f_s;
       let h_w := eta_w * kc_v * rho * delta;
       let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act;
       let h_eta := eta_f * eps_f;
       (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma38 * rho * f_s * (i_sp - f_sp) + (gamma38 ^ 2) * (rho ^ 2) * (f_s ^ 2))) ∧
       (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma38 * kc_v * (rho ^ 2) * delta * f_s)) ∧
       (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma38 * ka_v * (rho ^ 2) * delta * R_act * f_s)))) ∧
    (∀ (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ) (w_R : Vec) (X Xhat : Param3)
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
    (w_R : Vec) (X Xhat : Param3),
      S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) ∧
    (∀ (Hdd Hdt Htt uD utau yD ytau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (N M D4 : ℕ)
    (Xn Xnext Xhat Drift xi_step : Param4),
      let detH := Hdd * Htt - Hdt ^ 2;
    let aD := (Htt * uD - Hdt * utau) / detH;
    let atau := (-Hdt * uD + Hdd * utau) / detH;
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) ∧
    (-(1 / 2) * (uD * aD + utau * atau) =
        -(1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) ∧
    (dot4 N M D4 Xhat
        { p4_w := fun j => Xnext.p4_w j - Xn.p4_w j,
          p4_pi := fun j => Xnext.p4_pi j - Xn.p4_pi j,
          p4_mu := fun j => Xnext.p4_mu j - Xn.p4_mu j,
          p4_aux := fun j => Xnext.p4_aux j - Xn.p4_aux j }
      - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
      dot4 N M D4 Xhat
        { p4_w := fun j => Xnext.p4_w j - (Xn.p4_w j + Drift.p4_w j + xi_step.p4_w j),
          p4_pi := fun j => Xnext.p4_pi j - (Xn.p4_pi j + Drift.p4_pi j + xi_step.p4_pi j),
          p4_mu := fun j => Xnext.p4_mu j - (Xn.p4_mu j + Drift.p4_mu j + xi_step.p4_mu j),
          p4_aux := fun j => Xnext.p4_aux j - (Xn.p4_aux j + Drift.p4_aux j + xi_step.p4_aux j) })) ∧
    (∀ (eps m_pi m_mu0 sig_pi sig_mu0 a : ℝ)
    (heps0 : 0 < eps) (heps1 : eps < 1)
    (hspi : 0 < sig_pi) (hsmu0 : 0 < sig_mu0)
    {Omega : Type} (B2 : BiStdNormal Omega)
    (mD mtau s_t a_d b_d : ℝ),
      let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0)
    let pi_val := gauss_pdf m_pi sig_pi a
    let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a
    let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a
    let D_rv := fun w => mD + a_d * B2.BSN_Z1 w + b_d * B2.BSN_Z2 w
    let T_rv := fun w => mtau + s_t * B2.BSN_Z1 w
    let vD := a_d ^ 2 + b_d ^ 2
    let vT := s_t ^ 2
    let cDT := a_d * s_t
    (rho_val = rho_mix_rational eps L_ratio) ∧
    (0 < rho_val ∧ rho_val ≤ 1 / (1 - eps)) ∧
    ((1 : ℝ) / (1 - 1 / 4) = 4 / 3) ∧
    (mu_val * rho_val = pi_val ∧
      mu_val * (rho_val ^ 2) ≤ (1 / (1 - eps)) * pi_val) ∧
    (B2.BSN_E.E_val D_rv = mD) ∧
    (B2.BSN_E.E_val T_rv = mtau) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2) = mD ^ 2 + vD) ∧
    (B2.BSN_E.E_val (fun w => D_rv w * T_rv w) = mD * mtau + cDT) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w) =
      (mD ^ 2 + vD) * mtau + 2 * mD * cDT) ∧
    (B2.BSN_E.E_val (fun w => D_rv w ^ 2 * T_rv w ^ 2) =
      (mD ^ 2 + vD) * (mtau ^ 2 + vT) + 4 * mD * mtau * cDT + 2 * cDT ^ 2)) ∧
    (∀ (D B S_cnt : ℕ) (P A Q1 A_dyn Sigma_step : Mat) (bbar p0 p1 : Vec)
    (mu0 mu1 : ℕ → Vec) (W0 W1 : ℕ → Mat)
    (c_start : Vec) (h_step : ℕ → Vec) (i k j : ℕ)
    (hB : 0 < B) (hiD : i < D) (hkD : k < D)
    (hsymP : ∀ r s, r < D → s < D → P r s = P s r)
    (hsymS : ∀ r s, r < D → s < D → Sigma_step r s = Sigma_step s r)
    (hmass : sumN S_cnt (fun s => p0 s + p1 s) = 1),
      (let B_r := (B : ℝ);
     let R_mat := mat_mul D P (mat_trans A);
     let APA := mat_mul D (mat_mul D A P) (mat_trans A);
     let bbT := mat_outer bbar bbar;
     let I_p_A := mat_add mat_id A;
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s);
     (P i k + R_mat i k + mat_trans R_mat i k +
        (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) ∧
     (B = 1 →
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k)) ∧
    (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step;
     mat_trans P_next i k = P_next i k) ∧
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r);
     sumN S_cnt (fun s =>
        p0 s * (W0 s i k + mu0 s i * mu0 s k) +
        p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
     sumN S_cnt (fun s =>
        p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
        p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k)))) ∧
    (let C_B := acc_prefix B h_step;
     (c_start i + C_B i) * (c_start j + C_B j) =
     c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
     sumN B (fun k' =>
        acc_prefix k' h_step i * h_step k' j +
        h_step k' i * acc_prefix k' h_step j +
        h_step k' i * h_step k' j))) := by
  exact ⟨v0129_step01_fgf_and_rho_identity,
          v0129_step02_dirac_embedding_and_td_decomp,
          v0129_step03_multi_iteration_fourier_split,
          v0129_step04_gaussian_bilinear_expansion,
          v0129_step05_grouped_order_parameters,
          v0129_step06_macro_action_three_part_split,
          v0129_step07_causal_saddle_reduction,
          v0129_step08_dual_hst_and_langevin_grouping,
          v0129_step09_tilted_gaussian_and_wick_moments,
          v0129_step10_closed_macro_evolution_and_symmetry⟩

end V0129Cert
