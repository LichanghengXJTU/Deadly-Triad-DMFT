From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0071Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0071_step01_fgf_and_rho_identity.
Check @v0071_step02_dirac_embedding_and_td_decomp.
Check @v0071_step03_multi_iteration_fourier_split.
Check @v0071_step04_gaussian_bilinear_expansion.
Check @v0071_step05_grouped_order_parameters.
Check @v0071_step06_macro_action_three_part_split.
Check @v0071_step07_causal_saddle_reduction.
Check @v0071_step08_dual_hst_and_langevin_grouping.
Check @v0071_step09_tilted_gaussian_and_wick_moments.
Check @v0071_step10_closed_macro_evolution_and_symmetry.

Theorem v0071_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3)
         (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
         (S_cnt : nat) (p_cur : nat -> R)
         (P_pi P_mu0 : nat -> nat -> R),
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    (
      (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
       rho_mix_rational eps
         (likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0))) /\
      (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
       rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= 1 / (1 - eps)) /\
      (1 / (1 - (1 / 4)) = 4 / 3) /\
      (mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
       rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a =
       gauss_pdf m_pi sig_pi a /\
       mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a *
       (rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a ^ 2) <=
       (1 / (1 - eps)) * gauss_pdf m_pi sig_pi a)
    ) /\
    (
      (forall s, (s < S_cnt)%nat ->
         sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) /\
      sumN S_cnt (fun sp =>
        sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1
    )) /\
  (forall (P : Param3) (N M Bbatch : nat)
         (gamma eta_w eta_pi k0 rho Delta R_act sig_pi : R)
         (w_R : Vec) (phi psi : nat -> Vec) (s s_next : nat)
         (G : Vec -> Vec -> Vec -> R)
         (HN : 0 < INR N) (HM : 0 < INR M) (HB : 0 < INR Bbatch)
         (Hsig : 0 < sig_pi),
  (dirac_eval (p_w P)
      (fun w => dirac_eval (p_pi P)
        (fun thpi => dirac_eval (p_mu P) (fun thmu => G w thpi thmu)))
   = G (p_w P) (p_pi P) (p_mu P))
  /\
  (proj_V N phi w_R s + gamma * proj_V N phi (p_w P) s_next - proj_V N phi (p_w P) s
   = / sqrt (INR N) *
       (dot N (fun j => w_R j - p_w P j) (phi s)
        + gamma * dot N (p_w P) (phi s_next)))
  /\
  ((sqrt (INR Bbatch) * (eta_w / (INR Bbatch * sqrt (INR N)))) *
      (k0 * rho * Delta * proj_V N phi (p_w P) s)
    + (sqrt (INR Bbatch) * (eta_pi / (INR Bbatch * sqrt (INR M)))) *
      (force_pi sig_pi rho Delta R_act * proj_V M psi (p_pi P) s)
   = (eta_w / (sqrt (INR Bbatch) * sqrt (INR N))) *
      (k0 * rho * Delta * proj_V N phi (p_w P) s)
    + (eta_pi / (sqrt (INR Bbatch) * sqrt (INR M))) *
      ((rho * Delta * R_act / (sig_pi ^ 2)) * proj_V M psi (p_pi P) s))) /\
  (forall (L N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param3)
         (aux_path : nat -> AuxFieldsB)
         (s_of s_next_of : nat -> nat -> nat),
    sumN L (fun n =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi n) (psi n) w_R
        (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
        (aux_path n) (s_of n) (s_next_of n)) =
    sumN L (fun n =>
      S_kin_src_aux_step N M B b_mu
        (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)) +
    sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu
        (phi n) (psi n) w_R
        (X_path n) (Xhat_path n) (aux_path n)
        (s_of n) (s_next_of n))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (J1 J2 J3 K11 K12 K13 K22 K23 K33 : R),
    ( - (1 / 2) *
        sumN K_dim
          (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) *
        quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) *
        step04_bilin3
          (step04_K3 K11 K12 K13 K22 K23 K33)
          (step04_vec3 J1 J2 J3)
      = - (1 / 2) *
        (K11 * J1 ^ 2 + K22 * J2 ^ 2 + K33 * J3 ^ 2
         + 2 * K12 * J1 * J2 + 2 * K13 * J1 * J3
         + 2 * K23 * J2 * J3) )) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (kc ka rho0 : R) (Gw Gp : nat -> R),
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X) - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
     + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
    (sumN B (fun b : nat =>
       (kc * Gw b) * (kc * Gw b)
       + 2 * rho0 * (kc * Gw b) * (ka * Gp b)
       + (ka * Gp b) * (ka * Gp b)) =
     kc^2 * sumN B (fun b : nat => Gw b * Gw b)
     + 2 * rho0 * kc * ka * sumN B (fun b : nat => Gw b * Gp b)
     + ka^2 * sumN B (fun b : nat => Gp b * Gp b))) /\
  (forall (NN MM BBB : nat) (KB : KernelBlocks)
  (inv_sN inv_sM gamma kw kpi kmu : R)
  (w_R : Vec) (X Xhat : Param3)
  (yD ytau Fw Fpi Fmu : nat -> R)
  (OP : CollectiveOP) (L : ConjugateOP),
    (0 < BBB)%nat ->
  H_DD OP = h_DD NN KB (inv_sN ^ 2) gamma w_R (p_w X) ->
  H_Dtau OP = h_Dtau NN MM KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
  H_tautau OP = h_tautau MM KB (inv_sM ^ 2) (p_pi X) (p_mu X) ->
  U_wD OP = r_wD NN KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
  U_wtau OP = r_wtau NN MM KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
  U_piD OP = r_piD NN MM KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
  U_pitau OP = r_pitau MM KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
  U_muD OP = r_muD NN MM KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
  U_mutau OP = r_mutau MM KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
  INR BBB * Q_ww OP = sumN BBB (fun b => Fw b * Fw b) ->
  INR BBB * Q_pipi OP = sumN BBB (fun b => Fpi b * Fpi b) ->
  INR BBB * Q_mumu OP = sumN BBB (fun b => Fmu b * Fmu b) ->
  INR BBB * Q_wpi OP = sumN BBB (fun b => Fw b * Fpi b) ->
  INR BBB * Q_wmu OP = sumN BBB (fun b => Fw b * Fmu b) ->
  INR BBB * Q_pimu OP = sumN BBB (fun b => Fpi b * Fmu b) ->
  S_collective_pair (INR BBB) OP L +
  S_AC_exponent NN MM KB (INR BBB) inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
  sumN BBB (fun b =>
    S_traj_single_exponent
      (kw / sqrt (INR BBB)) (kpi / sqrt (INR BBB)) (kmu / sqrt (INR BBB))
      (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
  sumN BBB (fun b =>
    S_GA_expanded_RHS NN MM KB
      (kw / sqrt (INR BBB)) (Fw b) (yD b) inv_sN gamma
      (kpi / sqrt (INR BBB)) (Fpi b) (kmu / sqrt (INR BBB)) (Fmu b)
      (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M S : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (inv_S : R) (Phi : Mat) (cw_k : Vec),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
             + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
             + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
                 + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                 + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
                 + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                 + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
                 + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
    (forall s : nat,
       inv_S * sumN N (fun j : nat =>
         Phi s j * (inv_S * sumN S (fun t : nat => Phi t j * cw_k t)))
       =
       sumN S (fun t : nat =>
         gram_from_Phi N (inv_S * inv_S) Phi s t * cw_k t))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (N M : nat) (Xn Xnext Xhat Drift xi_step : Param3),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    let detH := Hdd * Htt - Hdt ^ 2 in
    let aD := (Htt * uD - Hdt * utau) / detH in
    let atau := (- Hdt * uD + Hdd * utau) / detH in
    (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
                    (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2)) -
       (1 / 2) * (uD * aD + utau * atau) =
     - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
       yD * uD + ytau * utau) /\
    (- (1 / 2) * (uD * aD + utau * atau) =
       - (1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)) /\
    (dot3 N M Xhat
       {| p_w := fun j => p_w Xnext j - p_w Xn j;
          p_pi := fun j => p_pi Xnext j - p_pi Xn j;
          p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
     - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
     dot3 N M Xhat
       {| p_w := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
          p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
          p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |})) /\
  (forall {Omega : Type} (B2 : BiStdNormal Omega)
    (eps m_pi m_mu0 sig_pi sig_mu0 a : R)
    (mD mtau s_t a_d b_d : R),
    0 < eps -> eps < 1 -> 0 < sig_pi -> 0 < sig_mu0 ->
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
     let pi_val := gauss_pdf m_pi sig_pi a in
     let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
     (rho_val = rho_mix_rational eps L_ratio) /\
     (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
     (1 / (1 - (1 / 4)) = 4 / 3) /\
     (mu_val * rho_val = pi_val /\
      mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val)) /\
    (let E := BSN_E Omega B2 in
     let Z1 := BSN_Z1 Omega B2 in
     let Z2 := BSN_Z2 Omega B2 in
     let tau := fun w => mtau + s_t * Z1 w in
     let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
     let v_tau := s_t ^ 2 in
     let c_Dt := a_d * s_t in
     let v_D := a_d ^ 2 + b_d ^ 2 in
     E_val Omega E Delta = mD /\
     E_val Omega E tau = mtau /\
     E_val Omega E (fun w => Delta w * tau w) = mD * mtau + c_Dt /\
     E_val Omega E (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D /\
     E_val Omega E (fun w => (Delta w) ^ 2 * tau w) =
       (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt /\
     E_val Omega E (fun w => (Delta w) ^ 2 * (tau w) ^ 2) =
       (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) +
       4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2)) /\
  (forall (D B : nat) (P A Q1 A_dyn Sigma_step : Mat) (bbar : Vec)
         (i k : nat) (S_cnt : nat) (p0 p1 : Vec)
         (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (c_start : Vec) (h_step : nat -> Vec)
         (N : nat) (inv_N : R) (Phi M1 M2 : Mat),
    (0 < B)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (let B_r := INR B in
     let R_mat := mat_mul D P (mat_trans A) in
     let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
     let bbT := mat_outer bbar bbar in
     let I_p_A := mat_add mat_id A in
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
     (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
     (B = 1%nat ->
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k))
    /\
    (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
     mat_trans P_next i k = P_next i k)
    /\
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) +
                            p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
     sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
                            p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))))
    /\
    (let C_B := acc_prefix B h_step in
     (c_start i + C_B i) * (c_start k + C_B k) =
     c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
     sumN B (fun m =>
       acc_prefix m h_step i * h_step m k +
       h_step m i * acc_prefix m h_step k +
       h_step m i * h_step m k))
    /\
    (let P1 := span_cov S_cnt N inv_N Phi M1 in
     let P2 := span_cov S_cnt N inv_N Phi M2 in
     let K := gram_from_Phi N inv_N Phi in
     frob_inner N P1 P2 =
     sumN S_cnt (fun s1 =>
       sumN S_cnt (fun s2 =>
         sumN S_cnt (fun t1 =>
           sumN S_cnt (fun t2 =>
             K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))))).
Proof.
  exact (conj (@v0071_step01_fgf_and_rho_identity)
    (conj (@v0071_step02_dirac_embedding_and_td_decomp)
    (conj (@v0071_step03_multi_iteration_fourier_split)
    (conj (@v0071_step04_gaussian_bilinear_expansion)
    (conj (@v0071_step05_grouped_order_parameters)
    (conj (@v0071_step06_macro_action_three_part_split)
    (conj (@v0071_step07_causal_saddle_reduction)
    (conj (@v0071_step08_dual_hst_and_langevin_grouping)
    (conj (@v0071_step09_tilted_gaussian_and_wick_moments)
    (@v0071_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
