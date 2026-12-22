From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0046Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0046_step01_fgf_and_rho_identity.
Check @v0046_step02_dirac_embedding_and_td_decomp.
Check @v0046_step03_multi_iteration_fourier_split.
Check @v0046_step04_gaussian_bilinear_expansion.
Check @v0046_step05_grouped_order_parameters.
Check @v0046_step06_macro_action_three_part_split.
Check @v0046_step07_causal_saddle_reduction.
Check @v0046_step08_dual_hst_and_langevin_grouping.
Check @v0046_step09_tilted_gaussian_and_wick_moments.
Check @v0046_step10_closed_macro_evolution_and_symmetry.

Theorem v0046_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M D4 : nat)
         (X_traj : Omega -> nat -> Param4)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0 /\
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
     rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur)) /\
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (Gfun : Y1 -> Y2 -> R)
         (N M : nat)
         (gamma cw cpi ceta kc sig_pi rho Delta a_act i_next : R)
         (phi : nat -> Vec)
         (w w_R phi_s_vec psi_s_vec psi_next_vec : Vec)
         (Phi : Param4) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1)
                                      (fun y2 => Gfun y1 y2)) =
       Gfun t1 (t2 t1)) /\
    (proj_V N phi w_R s +
       gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (Step02_tau M Phi psi_s_vec =
       dot M (p4_mu Phi) psi_s_vec / sqrt (INR M) -
       dot M (p4_pi Phi) psi_s_vec / sqrt (INR M)) /\
    (Step02_Ftotal cw cpi ceta kc sig_pi rho Delta
         (a_act - dot M (p4_pi Phi) psi_s_vec / sqrt (INR M))
         i_next gamma
         (Step02_f_eta M Phi psi_s_vec)
         (Step02_f_eta M Phi psi_next_vec)
         (dot N (p4_w Phi) phi_s_vec / sqrt (INR N))
         (dot M (p4_aux Phi) psi_s_vec / sqrt (INR M))
         (dot M (p4_aux Phi) psi_next_vec / sqrt (INR M)) =
       cw * kc * rho * Delta *
         (dot N (p4_w Phi) phi_s_vec / sqrt (INR N)) +
       cpi * (1 + dot M (p4_aux Phi) psi_s_vec / sqrt (INR M)) *
         rho * Delta *
         ((a_act - dot M (p4_pi Phi) psi_s_vec / sqrt (INR M)) /
            sig_pi ^ 2) *
         (dot M (p4_aux Phi) psi_s_vec / sqrt (INR M)) +
       ceta *
         (i_next +
          gamma * rho *
            (1 + dot M (p4_aux Phi) psi_s_vec / sqrt (INR M)) -
          (1 + dot M (p4_aux Phi) psi_next_vec / sqrt (INR M))) *
         (dot M (p4_aux Phi) psi_next_vec / sqrt (INR M)))) /\
  (forall (L N M D4 B : nat) (gamma b_mu b_aux4 cw cpi cmu c4 : R)
         (phi psi feat4 : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param4) (aux_path : nat -> AuxFieldsB)
         (F4_path fl4_path fhat4_path : nat -> nat -> R) (s_of s_next_of s4_of : nat -> nat -> nat),
    sumN L (fun n =>
      S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
        (aux_path n) (F4_path n) (fl4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n)) =
    sumN L (fun n =>
      S_kin_4sec_step N M D4 B b_mu b_aux4
        (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
        (aux_path n) (fl4_path n) (fhat4_path n)) +
    sumN L (fun n =>
      S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (Xhat_path n) (aux_path n) (F4_path n)
        (fhat4_path n) (s_of n) (s_next_of n) (s4_of n))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (n : nat) (K : Mat) (J : Vec),
    (- (1 / 2) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
       sumN n (fun i => J i * sumN n (fun j => K i j * J j))
     = - (1 / 2) *
       sumN n (fun i => sumN n (fun j => J i * K i j * J j)))) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X4 Xhat4 : Param4)
    (B : nat) (kc_v ka_v : R)
    (Gw Gp eps_seq qww qwp qwe qpp qpe qee : nat -> R)
    (eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp : R),
    sig_pi2 <> 0 ->
    (
      S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
        (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))
        (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))
      =
      (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4)))
       - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_pi (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4)))
       - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))))
      + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_pi (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4)))
         - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w X4) (p4_pi X4) (p4_mu X4))) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))))
      + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4)))
         - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))) (p_mu (mkParam3 (p4_w Xhat4) (p4_pi Xhat4) (p4_mu Xhat4))))
    )
    /\
    (
      sumN B (fun b =>
        (kc_v * Gw b) * ((kc_v * Gw b) * qww b + (ka_v * Gp b) * qwp b + eps_seq b * qwe b)
        + (ka_v * Gp b) * ((kc_v * Gw b) * qwp b + (ka_v * Gp b) * qpp b + eps_seq b * qpe b)
        + eps_seq b * ((kc_v * Gw b) * qwe b + (ka_v * Gp b) * qpe b + eps_seq b * qee b))
      =
      sumN B (fun b =>
        (kc_v * kc_v) * (Gw b * Gw b * qww b)
        + (kc_v * ka_v) * (2 * Gw b * Gp b * qwp b)
        + kc_v * (2 * Gw b * eps_seq b * qwe b)
        + (ka_v * ka_v) * (Gp b * Gp b * qpp b)
        + ka_v * (2 * Gp b * eps_seq b * qpe b)
        + eps_seq b * eps_seq b * qee b)
    )
    /\
    (
      (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))^2
      = (eta_f^2) * ((i_sp - f_sp)^2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma^2) * (rho^2) * (f_s^2))
    )
    /\
    (
      (eta_w * kc_v * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))
      = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho^2) * delta * f_s)
    )
    /\
    (
      ((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))
      = ((eta_pi * eta_f) / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho^2) * delta * R_act * f_s)
    )) /\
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
    H_Dtau OP = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
                     (p_w X) (p_pi X) (p_mu X) ->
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
         (w_R : Vec) (X Xhat : Param3)
         (Nphi Sdim : nat) (inv_Nphi : R) (Phi : Mat) (cvec : Vec) (s : nat),
    (let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
     let L0  := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
     S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
       - (1 / 2) * (yD^2 * Hdd + 2 * yD * ytau * Hdt + ytau^2 * Htt) /\
     S_collective_pair B_r OP0 L0 = 0 /\
     S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
       - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) +
                LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) +
                LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) +
                LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) +
                LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) +
                LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat)) -
       (1 / 2) * (kw^2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) +
                  kpi^2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) +
                  kmu^2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) +
                  2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) +
                  2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) +
                  2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\
    (sumN Sdim
       (fun t => gram_from_Phi Nphi (inv_Nphi * inv_Nphi) Phi s t * cvec t)
     = inv_Nphi *
       sumN Nphi
         (fun j => Phi s j *
           (inv_Nphi * sumN Sdim (fun t => Phi t j * cvec t))))) /\
  (forall (N M D4 : nat) (Hdd Hdt Htt uD utau yD ytau : R)
         (Xn Xnext Xhat Drift xi_step : Param4),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (
      (- (1 / 2) *
         ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
          - (Hdd * (((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) ^ 2)
             + 2 * Hdt * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) *
                 ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
             + Htt * (((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) ^ 2)))
       - (1 / 2) *
         (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
          + utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))
       = - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2))
      /\
      (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
       + Hdt * (yD * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
                + ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)))
       + Htt * ytau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
       = yD * uD + ytau * utau)
      /\
      (- (1 / 2) *
         (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))
          + utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))
       = - (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
           (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
    )
    /\
    (
      dot4 N M D4 Xhat
        {| p4_w := fun j => p4_w Xnext j - p4_w Xn j;
           p4_pi := fun j => p4_pi Xnext j - p4_pi Xn j;
           p4_mu := fun j => p4_mu Xnext j - p4_mu Xn j;
           p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
      - dot4 N M D4 Xhat Drift
      - dot4 N M D4 Xhat xi_step
      = dot4 N M D4 Xhat
          {| p4_w := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
             p4_pi := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
             p4_mu := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
             p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |}
    )) /\
  (forall (sig_pi sig_mu tau xi : R) (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
    (let h := 2 * sig_mu ^ 2 - sig_pi ^ 2 in
       - (xi ^ 2) / 2 + 2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2) =
       - (h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 + (tau ^ 2) / h)
    /\
    (let E := BSN_E Omega B2 in
     let Z1 := BSN_Z1 Omega B2 in
     let Z2 := BSN_Z2 Omega B2 in
     let tau_f := fun w : Omega => mtau + s_t * Z1 w in
     let Delta := fun w : Omega => mD + a_d * Z1 w + b_d * Z2 w in
     let v_tau := s_t ^ 2 in
     let c_Dt := a_d * s_t in
     let v_D := a_d ^ 2 + b_d ^ 2 in
     E_val Omega E (fun w : Omega => (Delta w) ^ 2 * (tau_f w) ^ 2) =
       (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2)) /\
  (forall (D B S_cnt N : nat) (inv_N : R)
         (P A_dyn Q1 Sigma_step : Mat) (bbar : Vec)
         (Phi M1 M2 : Mat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
         (W0 W1 : nat -> Mat) (c_start : Vec) (h_step : nat -> Vec)
         (i k : nat)
         (HBpos : (0 < B)%nat) (HiD : (i < D)%nat) (HkD : (k < D)%nat)
         (HP_sym : forall r s : nat, (r < D)%nat -> (s < D)%nat -> P r s = P s r)
         (HSigma_sym : forall r s : nat, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r)
         (Hprob : sumN S_cnt (fun s => p0 s + p1 s) = 1),
    (let B_r := INR B in
     let R_mat := mat_mul D P (mat_trans A_dyn) in
     let APA := mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn) in
     let bbT := mat_outer bbar bbar in
     let I_p_A := mat_add mat_id A_dyn in
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
     (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
     (B = 1%nat -> mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A_dyn) i k + mat_mul D A_dyn P i k + Q1 i k - bbT i k))
    /\
    (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
     mat_trans P_next i k = P_next i k)
    /\
    (let P1 := span_cov S_cnt N inv_N Phi M1 in
     let P2 := span_cov S_cnt N inv_N Phi M2 in
     let K := gram_from_Phi N inv_N Phi in
     frob_inner N P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))))
    /\
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
     sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))))
    /\
    (let C_B := acc_prefix B h_step in
     (c_start i + C_B i) * (c_start k + C_B k) =
     c_start i * c_start k + c_start i * C_B k + C_B i * c_start k +
     sumN B (fun k0 => acc_prefix k0 h_step i * h_step k0 k + h_step k0 i * acc_prefix k0 h_step k + h_step k0 i * h_step k0 k))).
Proof.
  exact (conj (@v0046_step01_fgf_and_rho_identity)
    (conj (@v0046_step02_dirac_embedding_and_td_decomp)
    (conj (@v0046_step03_multi_iteration_fourier_split)
    (conj (@v0046_step04_gaussian_bilinear_expansion)
    (conj (@v0046_step05_grouped_order_parameters)
    (conj (@v0046_step06_macro_action_three_part_split)
    (conj (@v0046_step07_causal_saddle_reduction)
    (conj (@v0046_step08_dual_hst_and_langevin_grouping)
    (conj (@v0046_step09_tilted_gaussian_and_wick_moments)
    (@v0046_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
