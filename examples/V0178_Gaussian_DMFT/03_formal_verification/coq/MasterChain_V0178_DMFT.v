From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0178Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0178_step01_fgf_and_rho_identity.
Check @v0178_step02_dirac_embedding_and_td_decomp.
Check @v0178_step03_multi_iteration_fourier_split.
Check @v0178_step04_gaussian_bilinear_expansion.
Check @v0178_step05_grouped_order_parameters.
Check @v0178_step06_macro_action_three_part_split.
Check @v0178_step07_causal_saddle_reduction.
Check @v0178_step08_dual_hst_and_langevin_grouping.
Check @v0178_step09_tilted_gaussian_and_wick_moments.
Check @v0178_step10_closed_macro_evolution_and_symmetry.

Theorem v0178_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega)
         (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0) /\
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
     rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
     sumN S_cnt p_cur)) /\
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi eta_f eta_mu rho Delta k_a sig_pi R_act phi_s psi_s psi_next
          iprime f_eta f_eta_next theta_pi_val theta_mu_val : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    0 < sig_pi ->
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) /\ 
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\ 
    (((eta_w / (INR B * sqrt (INR N))) * (rho * Delta * phi_s) +
      (eta_pi / (INR B * sqrt (INR M))) * (k_a * force_pi sig_pi rho Delta R_act * psi_s) +
      (eta_f / (INR B * sqrt (INR M))) * ((iprime + gamma * rho * f_eta - f_eta_next) * psi_next) +
      eta_mu * (theta_pi_val - theta_mu_val))
     =
     (eta_w * (rho * Delta * phi_s) / (INR B * sqrt (INR N)) +
      eta_pi * (k_a * force_pi sig_pi rho Delta R_act * psi_s) / (INR B * sqrt (INR M)) +
      eta_f * ((iprime + gamma * rho * f_eta - f_eta_next) * psi_next) / (INR B * sqrt (INR M)) +
      eta_mu * (theta_pi_val - theta_mu_val)))) /\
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
        (X_path n) (Xhat_path n) (aux_path n)
        (F4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n))) /\
  (forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q : nat -> R)
         (N : nat) (K : nat -> nat -> R) (P : Param4),
    ( - (1 / 2) * sumN K_dim (fun k : nat =>
        (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) *
        ( dot N (fun i : nat => p4_w P i + p4_pi P i)
              (fun i : nat => sumN N (fun j : nat =>
                 K i j * (p4_w P j + p4_pi P j)))
        + dot N (fun i : nat => p4_mu P i + p4_aux P i)
              (fun i : nat => sumN N (fun j : nat =>
                 K i j * (p4_mu P j + p4_aux P j))) )
      = - (1 / 2) *
        ( sumN N (fun i : nat => sumN N (fun j : nat =>
             K i j * (p4_w P i + p4_pi P i) * (p4_w P j + p4_pi P j)))
        + sumN N (fun i : nat => sumN N (fun j : nat =>
             K i j * (p4_mu P i + p4_aux P i) * (p4_mu P j + p4_aux P j))) ) )) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param4) (n : nat) (kc ka : R)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma38 : R),
  sig_pi2 <> 0 ->
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
       (mkParam3 (p4_w X) (p4_pi X) (p4_mu X))
       (mkParam3 (p4_w Xhat) (p4_pi Xhat) (p4_mu Xhat)) =
     (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R (p4_w X)
        - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p4_w X) (p4_pi X) (p4_mu X)
        - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) (p4_pi X) (p4_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p4_w X) (p4_w Xhat)
        - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p4_w Xhat) (p4_pi X) (p4_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p4_w X) (p4_pi Xhat)
        - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p4_pi X) (p4_mu X) (p4_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p4_w X) (p4_mu Xhat)
        - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p4_pi X) (p4_mu X) (p4_mu Xhat))
     + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB) (p4_w Xhat) (p4_w Xhat)
        - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p4_pi Xhat) (p4_pi Xhat)
        - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p4_mu Xhat) (p4_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p4_w Xhat) (p4_pi Xhat)
        - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p4_w Xhat) (p4_mu Xhat)
        - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p4_pi Xhat) (p4_mu Xhat)))
    /\
    (sumN n (fun i : nat => (kc * (p4_w X i) + ka * (p4_aux X i)) ^ 2) =
       kc ^ 2 * sumN n (fun i : nat => (p4_w X i) ^ 2)
       + 2 * kc * ka * sumN n (fun i : nat => (p4_w X i) * (p4_aux X i))
       + ka ^ 2 * sumN n (fun i : nat => (p4_aux X i) ^ 2))
    /\
    (let eps_f := (i_sp - f_sp) + gamma38 * rho * f_s in
     let h_w := eta_w * kc_v * rho * delta in
     let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
     let h_eta := eta_f * eps_f in
     (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2
                                  + 2 * gamma38 * rho * f_s * (i_sp - f_sp)
                                  + (gamma38 ^ 2) * (rho ^ 2) * (f_s ^ 2)))
     /\
     (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp)
                                       + gamma38 * kc_v * (rho ^ 2) * delta * f_s))
     /\
     (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp)
                                                    + gamma38 * ka_v * (rho ^ 2) * delta * R_act * f_s)))) /\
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
      sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b => S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (Sdim : nat),
    (
      let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
      let L0  := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
      S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
        - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
      S_collective_pair B_r OP0 L0 = 0 /\
      S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
        - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
               + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
               + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
               + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
               + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
               + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
        - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
                   + kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                   + kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
                   + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                   + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
                   + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))
    ) /\
    (forall t : nat,
      inv_sN * sumN N (fun j =>
        Phi t j * (inv_sN * sumN Sdim (fun s => Phi s j * c s)))
      = sumN Sdim (fun s =>
          gram_from_Phi N (inv_sN * inv_sN) Phi t s * c s))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R),
  Hdd * Htt - Hdt ^ 2 <> 0 ->
  let detH := Hdd * Htt - Hdt ^ 2 in
  let aD := (Htt * uD - Hdt * utau) / detH in
  let atau := (- Hdt * uD + Hdd * utau) / detH in
  (
    (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
                  (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
      - (1 / 2) * (uD * aD + utau * atau) =
     - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
     yD * uD + ytau * utau) /\
    (- (1 / 2) * (uD * aD + utau * atau) =
     - (1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
  ) /\
  forall (N M D4 : nat) (Xn Xnext Xhat Drift xi_step : Param4),
    dot4 N M D4 Xhat
      {| p4_w := fun j => p4_w Xnext j - p4_w Xn j;
         p4_pi := fun j => p4_pi Xnext j - p4_pi Xn j;
         p4_mu := fun j => p4_mu Xnext j - p4_mu Xn j;
         p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
    - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
    dot4 N M D4 Xhat
      {| p4_w := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
         p4_pi := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
         p4_mu := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
         p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |}) /\
  (forall (sig_pi sig_mu tau xi : R) (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2 in
    (- (xi ^ 2) / 2 +
       2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2) =
       - (h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 +
       (tau ^ 2) / h) /\
    (let E := BSN_E Omega B2 in
     let Z1 := BSN_Z1 Omega B2 in
     let Z2 := BSN_Z2 Omega B2 in
     let tau_w := fun w => mtau + s_t * Z1 w in
     let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
     let v_tau := s_t ^ 2 in
     let c_Dt := a_d * s_t in
     let v_D := a_d ^ 2 + b_d ^ 2 in
     E_val Omega E Delta = mD /\
     E_val Omega E tau_w = mtau /\
     E_val Omega E (fun w => Delta w * tau_w w) = mD * mtau + c_Dt /\
     E_val Omega E (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D /\
     E_val Omega E (fun w => (Delta w) ^ 2 * tau_w w) =
       (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt /\
     E_val Omega E (fun w => (Delta w) ^ 2 * (tau_w w) ^ 2) =
       (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2)) /\
  (forall (D B S_cnt N : nat)
         (P A Q1 P2 A_dyn Sigma_step : Mat)
         (bbar : Vec)
         (i k : nat)
         (inv_N : R)
         (Phi M1 M2 : Mat)
         (p0 p1 : Vec)
         (mu0 mu1 : nat -> Vec)
         (W0 W1 : nat -> Mat)
         (c_start : Vec)
         (h_step : nat -> Vec)
         (j : nat)
         (H_B : (0 < B)%nat)
         (H_i : (i < D)%nat)
         (H_k : (k < D)%nat)
         (H_symP : forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r)
         (H_symP2 : forall r s, (r < D)%nat -> (s < D)%nat -> P2 r s = P2 s r)
         (H_symSigma : forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r)
         (H_sum : sumN S_cnt (fun s => p0 s + p1 s) = 1),
  (
    (let br := INR B in
     let r_mat := mat_mul D P (mat_trans A) in
     let apa := mat_mul D (mat_mul D A P) (mat_trans A) in
     let bbt := mat_outer bbar bbar in
     let ip_a := mat_add mat_id A in
     let deff := fun r s => (1 / br) * (Q1 r s - bbt r s - apa r s) in
     (P i k + r_mat i k + mat_trans r_mat i k + (1 / br) * (Q1 i k - bbt i k) + ((br - 1) / br) * apa i k =
      mat_mul D (mat_mul D ip_a P) (mat_trans ip_a) i k + deff i k) /\
     (B = 1%nat -> mat_mul D (mat_mul D ip_a P) (mat_trans ip_a) i k + deff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbt i k))
    /\
    (
      (let p_next := mat_add (mat_mul D (mat_mul D A_dyn P2) (mat_trans A_dyn)) Sigma_step in
       mat_trans p_next i k = p_next i k)
      /\
      (
        (let p1_span := span_cov S_cnt N inv_N Phi M1 in
         let p2_span := span_cov S_cnt N inv_N Phi M2 in
         let K := gram_from_Phi N inv_N Phi in
         frob_inner N p1_span p2_span =
         sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))))
        /\
        (
          (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
           sumN S_cnt (fun s => p0 s * (W0 s i k + mu0 s i * mu0 s k) + p1 s * (W1 s i k + mu1 s i * mu1 s k)) - cbar i * cbar k =
           sumN S_cnt (fun s => p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) + p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))))
          /\
          (let C_B := acc_prefix B h_step in
           (c_start i + C_B i) * (c_start j + C_B j) =
           c_start i * c_start j + c_start i * C_B j + C_B i * c_start j +
           sumN B (fun kq => acc_prefix kq h_step i * h_step kq j + h_step kq i * acc_prefix kq h_step j + h_step kq i * h_step kq j))
        )
      )
    )
  )).
Proof.
  exact (conj (@v0178_step01_fgf_and_rho_identity)
    (conj (@v0178_step02_dirac_embedding_and_td_decomp)
    (conj (@v0178_step03_multi_iteration_fourier_split)
    (conj (@v0178_step04_gaussian_bilinear_expansion)
    (conj (@v0178_step05_grouped_order_parameters)
    (conj (@v0178_step06_macro_action_three_part_split)
    (conj (@v0178_step07_causal_saddle_reduction)
    (conj (@v0178_step08_dual_hst_and_langevin_grouping)
    (conj (@v0178_step09_tilted_gaussian_and_wick_moments)
    (@v0178_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
