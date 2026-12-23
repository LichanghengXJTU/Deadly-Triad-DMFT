From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0143Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0143_step01_fgf_and_rho_identity.
Check @v0143_step02_dirac_embedding_and_td_decomp.
Check @v0143_step03_multi_iteration_fourier_split.
Check @v0143_step04_gaussian_bilinear_expansion.
Check @v0143_step05_grouped_order_parameters.
Check @v0143_step06_macro_action_three_part_split.
Check @v0143_step07_causal_saddle_reduction.
Check @v0143_step08_dual_hst_and_langevin_grouping.
Check @v0143_step09_tilted_gaussian_and_wick_moments.
Check @v0143_step10_closed_macro_evolution_and_symmetry.

Theorem v0143_complete_dmft_derivation_certified :
  (forall (Omega : Type) (E : NormExpectation Omega) (L N M : nat)
    (X_traj : Omega -> nat -> Param3)
    (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
    (m_pi m_mu sig_pi sig_mu xi : R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    0 < sig_pi ->
    0 < sig_mu ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur) /\
  (forall (Y1 Y2 : Type)
         (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M Bbatch : nat)
         (gamma eta_w eta_pi sig_pi eta_mu : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (HN : 0 < INR N)
         (k_c k_a : R)
         (rho Delta : nat -> R)
         (phi_scalar psi_scalar : R)
         (R_act : nat -> R)
         (c_w c_pi : R)
         (Hcw : c_w = eta_w / (INR Bbatch * sqrt (INR N)))
         (Hcpi : c_pi = eta_pi / (INR Bbatch * sqrt (INR M)))
         (theta_pi_vec theta_mu_vec : Vec),
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
     = G t1 (t2 t1))
  /\ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = / sqrt (INR N) *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
  /\ (sumN Bbatch (fun b => c_w * (k_c * rho b * Delta b * phi_scalar))
      = (eta_w / (INR Bbatch * sqrt (INR N))) *
          sumN Bbatch (fun b => k_c * rho b * Delta b * phi_scalar))
  /\ (sumN Bbatch
        (fun b => c_pi * (k_a * psi_scalar *
                           force_pi sig_pi (rho b) (Delta b) (R_act b)))
      = (eta_pi / (INR Bbatch * sqrt (INR M))) *
          sumN Bbatch
            (fun b => k_a * psi_scalar *
                        force_pi sig_pi (rho b) (Delta b) (R_act b)))
  /\ (dot N
        (fun j => theta_mu_vec j + eta_mu * (theta_pi_vec j - theta_mu_vec j))
        (phi s)
      = (1 - eta_mu) * dot N theta_mu_vec (phi s)
        + eta_mu * dot N theta_pi_vec (phi s))) /\
  (forall (L N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param3)
         (aux_path : nat -> AuxFieldsB)
         (s_of s_next_of : nat -> nat -> nat),
    sumN L
      (fun n =>
         S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
           (phi n) (psi n) w_R
           (X_path n) (X_path (S n))
           (Xhat_path n) (J_path n) (aux_path n)
           (s_of n) (s_next_of n)) =
    sumN L
      (fun n =>
         S_kin_src_aux_step N M B b_mu
           (X_path n) (X_path (S n))
           (Xhat_path n) (J_path n) (aux_path n)) +
    sumN L
      (fun n =>
         S_feature_linear_step N M B gamma cw cpi cmu
           (phi n) (psi n) w_R
           (X_path n) (Xhat_path n) (aux_path n)
           (s_of n) (s_next_of n))) /\
  (forall (D K_dim N : nat) (L_mat K : Mat) (q J : Vec),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) * dot N J (fun i => sumN N (fun j => K i j * J j))
      = - (1 / 2) * sumN N (fun i => sumN N (fun j => K i j * J i * J j)))) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (Bbatch invB invsB half : R)
    (xD xT FwD FwT FpD FpT FmD FmT : Vec)
    (kc ka Rww Rpp Rwp Rwm Rpm : R)
    (GwD GwT GpD GpT GmD GmT : Vec),
    2 * half = 1 ->
    Bbatch * invB = 1 ->
    invsB * invsB = invB ->
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma
       cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma
              w_R (p_w X)
        - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma
              w_R (p_w X) (p_pi X) (p_mu X)
        - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2)
              (p_pi X) (p_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma
              w_R (p_w X) (p_w Xhat)
        - (cw * Fw) * ytau * r_wtau N M KB inv_sM
              (p_w Xhat) (p_pi X) (p_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma
              w_R (p_w X) (p_pi Xhat)
        - (cpi * Fpi) * ytau * r_pitau M KB inv_sM
              (p_pi X) (p_mu X) (p_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma
              w_R (p_w X) (p_mu Xhat)
        - (cmu * Fmu) * ytau * r_mutau M KB inv_sM
              (p_pi X) (p_mu X) (p_mu Xhat))
     + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB)
              (p_w Xhat) (p_w Xhat)
        - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB)
              (p_pi Xhat) (p_pi Xhat)
        - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB)
              (p_mu Xhat) (p_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB)
              (p_w Xhat) (p_pi Xhat)
        - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB)
              (p_w Xhat) (p_mu Xhat)
        - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB)
              (p_pi Xhat) (p_mu Xhat)))
    /\
    (Step05_Scompact B half xD xT FwD FwT FpD FpT FmD FmT =
     Step05_Sgrouped Bbatch half invB invsB B xD xT
       FwD FwT FpD FpT FmD FmT)
    /\
    (Rww + Step05_Qpair B invB
        (fun b : nat => kc * GwD b) (fun b : nat => kc * GwT b)
        (fun b : nat => kc * GwD b) (fun b : nat => kc * GwT b)
     = Rww + kc ^ 2 *
        Step05_Qpair B invB GwD GwT GwD GwT)
    /\
    (Rpp + Step05_Qpair B invB
        (fun b : nat => ka * GpD b) (fun b : nat => ka * GpT b)
        (fun b : nat => ka * GpD b) (fun b : nat => ka * GpT b)
     = Rpp + ka ^ 2 *
        Step05_Qpair B invB GpD GpT GpD GpT)
    /\
    (Rwp + Step05_Qpair B invB
        (fun b : nat => kc * GwD b) (fun b : nat => kc * GwT b)
        (fun b : nat => ka * GpD b) (fun b : nat => ka * GpT b)
     = Rwp + kc * ka *
        Step05_Qpair B invB GwD GwT GpD GpT)
    /\
    (Rwm + Step05_Qpair B invB
        (fun b : nat => kc * GwD b) (fun b : nat => kc * GwT b)
        (fun b : nat => 1 * GmD b) (fun b : nat => 1 * GmT b)
     = Rwm + kc *
        Step05_Qpair B invB GwD GwT GmD GmT)
    /\
    (Rpm + Step05_Qpair B invB
        (fun b : nat => ka * GpD b) (fun b : nat => ka * GpT b)
        (fun b : nat => 1 * GmD b) (fun b : nat => 1 * GmT b)
     = Rpm + ka *
        Step05_Qpair B invB GpD GpT GmD GmT)) /\
  (forall (N M B : nat) (KB : KernelBlocks)
         (inv_sN inv_sM gamma kw kpi kmu : R)
         (w_R : Vec) (X Xhat : Param3)
         (yD ytau Fw Fpi Fmu : nat -> R)
         (OP : CollectiveOP) (L : ConjugateOP),
    (0 < B)%nat ->
    let B_r := INR B in
    let cw := kw / sqrt B_r in
    let cpi := kpi / sqrt B_r in
    let cmu := kmu / sqrt B_r in
    H_DD OP = h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X) ->
    H_Dtau OP = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
    H_tautau OP = h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X) ->
    U_wD OP = r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
    U_wtau OP = r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
    U_piD OP = r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
    U_pitau OP = r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
    U_muD OP = r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
    U_mutau OP = r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
    B_r * Q_ww OP = sumN B (fun b => Fw b * Fw b) ->
    B_r * Q_pipi OP = sumN B (fun b => Fpi b * Fpi b) ->
    B_r * Q_mumu OP = sumN B (fun b => Fmu b * Fmu b) ->
    B_r * Q_wpi OP = sumN B (fun b => Fw b * Fpi b) ->
    B_r * Q_wmu OP = sumN B (fun b => Fw b * Fmu b) ->
    B_r * Q_pimu OP = sumN B (fun b => Fpi b * Fmu b) ->
    S_collective_pair B_r OP L +
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
    sumN B (fun b =>
      S_traj_single_exponent cw cpi cmu (yD b) (ytau b)
        (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma
        cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M : nat) (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
      = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)
    /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\
    (forall (Nfeat Sdim : nat) (Phi : Mat) (c : Vec)
            (inv_feat : R) (s : nat),
        inv_feat * sumN Nfeat (fun j => Phi s j *
          (inv_feat * sumN Sdim (fun t => Phi t j * c t)))
        = sumN Sdim (fun t =>
            gram_from_Phi Nfeat (inv_feat * inv_feat) Phi s t * c t))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R) (N M : nat)
         (Xn Xnext Xhat Drift xi_step : Param3),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ((let detH := Hdd * Htt - Hdt ^ 2 in
      let aD := (Htt * uD - Hdt * utau) / detH in
      let atau := (- Hdt * uD + Hdd * utau) / detH in
      (- (1 / 2) *
         ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
          - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
       - (1 / 2) * (uD * aD + utau * atau) =
       - (1 / 2) *
         (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
      (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD)
       + Htt * ytau * atau = yD * uD + ytau * utau) /\
      (- (1 / 2) * (uD * aD + utau * atau) =
       - (1 / (2 * detH)) *
         (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))
     /\
     (dot3 N M Xhat
        {| p_w := fun j => p_w Xnext j - p_w Xn j;
           p_pi := fun j => p_pi Xnext j - p_pi Xn j;
           p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
      - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
      dot3 N M Xhat
        {| p_w := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
           p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
           p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |} ))) /\
  (forall (sig_pi sig_mu tau xi : R) (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    (let h := 2 * sig_mu ^ 2 - sig_pi ^ 2 in
     h <> 0 ->
     ((- (xi ^ 2) / 2 +
         2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2)
        = - (h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + (tau ^ 2) / h)
      /\
      (E_val Omega (BSN_E Omega B2)
         (fun w => ((mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2) *
                   ((mtau + s_t * BSN_Z1 Omega B2 w) ^ 2))
        = (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2)
          + 4 * mD * mtau * (a_d * s_t)
          + 2 * (a_d * s_t) ^ 2)))) /\
  ((forall (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat),
     (0 < B)%nat -> (i < D)%nat -> (k < D)%nat ->
     (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
     let B_r := INR B in
     let R_mat := mat_mul D P (mat_trans A) in
     let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
     let bbT := mat_outer bbar bbar in
     let I_p_A := mat_add mat_id A in
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
     (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) +
        ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
     (B = 1%nat ->
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k))
  /\
  (forall (D : nat) (P A_dyn Sigma_step : Mat) (i k : nat),
     (i < D)%nat -> (k < D)%nat ->
     (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
     (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
     let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
     mat_trans P_next i k = P_next i k)
  /\
  (forall (S_cnt : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
          (W0 W1 : nat -> Mat) (i k : nat),
     sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
     let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) +
                          p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
     sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
                          p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))))
  /\
  (forall (B : nat) (c_start : Vec) (h_step : nat -> Vec) (i j : nat),
     let C_B := acc_prefix B h_step in
     (c_start i + C_B i) * (c_start j + C_B j) =
     c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
     sumN B (fun k => acc_prefix k h_step i * h_step k j +
                      h_step k i * acc_prefix k h_step j + h_step k i * h_step k j))
  /\
  (forall (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat),
     let P1 := span_cov S_cnt N inv_N Phi M1 in
     let P2 := span_cov S_cnt N inv_N Phi M2 in
     let K := gram_from_Phi N inv_N Phi in
     frob_inner N P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 =>
       K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))))).
Proof.
  exact (conj (@v0143_step01_fgf_and_rho_identity)
    (conj (@v0143_step02_dirac_embedding_and_td_decomp)
    (conj (@v0143_step03_multi_iteration_fourier_split)
    (conj (@v0143_step04_gaussian_bilinear_expansion)
    (conj (@v0143_step05_grouped_order_parameters)
    (conj (@v0143_step06_macro_action_three_part_split)
    (conj (@v0143_step07_causal_saddle_reduction)
    (conj (@v0143_step08_dual_hst_and_langevin_grouping)
    (conj (@v0143_step09_tilted_gaussian_and_wick_moments)
    (@v0143_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
