From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0153Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0153_step01_fgf_and_rho_identity.
Check @v0153_step02_dirac_embedding_and_td_decomp.
Check @v0153_step03_multi_iteration_fourier_split.
Check @v0153_step04_gaussian_bilinear_expansion.
Check @v0153_step05_grouped_order_parameters.
Check @v0153_step06_macro_action_three_part_split.
Check @v0153_step07_causal_saddle_reduction.
Check @v0153_step08_dual_hst_and_langevin_grouping.
Check @v0153_step09_tilted_gaussian_and_wick_moments.
Check @v0153_step10_closed_macro_evolution_and_symmetry.

Theorem v0153_complete_dmft_derivation_certified :
  (forall (Omega : Type)
         (E : NormExpectation Omega)
         (L N M D4 : nat)
         (X_traj : Omega -> nat -> Param4),
    FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0
    /\
    (forall (m_pi m_mu sig_pi sig_mu xi : R),
        0 < sig_pi -> 0 < sig_mu ->
        rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
        rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi)
    /\
    (forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
        (forall s : nat, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
        sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
        sumN S_cnt p_cur)) /\
  (forall (N M B : nat)
         (gamma sig_pi eta_f rho Delta R_act ind : R)
         (Phi psi psi' : nat -> Vec)
         (w wR : Vec)
         (p : Param4)
         (s s_next : nat)
         (G : nat -> nat -> R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    sig_pi <> 0 ->
    dirac_eval s (fun s0 : nat => dirac_eval s_next (fun s1 : nat => G s0 s1)) = G s s_next /\
    (proj_V N Phi wR s + gamma * proj_V N Phi w s_next - proj_V N Phi w s =
       / sqrt (INR N) * (dot N (fun j => wR j - w j) (Phi s) +
                          gamma * dot N w (Phi s_next))) /\
    ((sig_pi ^ 2 + 1) * rho * Delta * R_act *
       (1 + dot M (p4_aux p) (psi s) / sqrt (INR M)) *
       dot M (p4_pi p) (psi s) / sig_pi ^ 2 =
     rho * Delta * R_act *
       (1 + dot M (p4_aux p) (psi s) / sqrt (INR M)) *
       dot M (p4_pi p) (psi s) +
     rho * Delta * R_act *
       (1 + dot M (p4_aux p) (psi s) / sqrt (INR M)) *
       dot M (p4_pi p) (psi s) / sig_pi ^ 2) /\
    (eta_f / (INR B * sqrt (INR M)) *
       (INR B * dot M (p4_pi p) (psi' s_next) *
          (ind + gamma * rho *
             (1 + dot M (p4_aux p) (psi s) / sqrt (INR M)) -
           (1 + dot M (p4_aux p) (psi' s_next) / sqrt (INR M)))) =
     eta_f / sqrt (INR M) * dot M (p4_pi p) (psi' s_next) *
       ((gamma * rho - 1) + ind +
        (gamma * rho * dot M (p4_aux p) (psi s) -
         dot M (p4_aux p) (psi' s_next)) / sqrt (INR M)))) /\
  (forall (L N M D4 B : nat) (gamma b_mu b_aux4 cw cpi cmu c4 : R)
         (phi psi feat4 : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param4) (aux_path : nat -> AuxFieldsB)
         (F4_path fl4_path fhat4_path : nat -> nat -> R)
         (s_of s_next_of s4_of : nat -> nat -> nat),
    sumN L
      (fun n =>
         S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
           (phi n) (psi n) (feat4 n) w_R
           (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
           (aux_path n) (F4_path n) (fl4_path n) (fhat4_path n)
           (s_of n) (s_next_of n) (s4_of n)) =
    sumN L
      (fun n =>
         S_kin_4sec_step N M D4 B b_mu b_aux4
           (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
           (aux_path n) (fl4_path n) (fhat4_path n)) +
    sumN L
      (fun n =>
         S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
           (phi n) (psi n) (feat4 n) w_R
           (X_path n) (Xhat_path n) (aux_path n)
           (F4_path n) (fhat4_path n)
           (s_of n) (s_next_of n) (s4_of n))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (Kmat : Mat) (p : Param4),
    (- (1 / 2) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
     = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
       dot D q (fun j => sumN D (fun i => Kmat i j * q i))
     = - (1 / 2) *
       sumN D (fun j => sumN D (fun i => Kmat i j * q j * q i)))
    /\
    (sumN D (fun j => sumN D (fun i => Kmat i j * q j * q i))
     = sumN D (fun i => sumN D (fun j => Kmat i j * q i * q j)))) /\
  (forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param4)
         (Bbatch : nat) (Kbatch : nat -> nat -> R) (Gw Gpi : nat -> R)
         (kc ka : R)
         (eta_w eta_pi eta_f sig_pi2 rho dlt R_act i_sp f_s f_sp gamma_eta : R)
         (Hsig : sig_pi2 <> 0),
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
      (step05_p3_of_p4 X) (step05_p3_of_p4 Xhat) =
      (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R
           (p_w (step05_p3_of_p4 X))
       - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
           (p_w (step05_p3_of_p4 X)) (p_pi (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 X))
       - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2)
           (p_pi (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 X)))
    + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R
           (p_w (step05_p3_of_p4 X)) (p_w (step05_p3_of_p4 Xhat))
       - (cw * Fw) * ytau * r_wtau N M KB inv_sM
           (p_w (step05_p3_of_p4 Xhat)) (p_pi (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 X))
       - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R
           (p_w (step05_p3_of_p4 X)) (p_pi (step05_p3_of_p4 Xhat))
       - (cpi * Fpi) * ytau * r_pitau M KB inv_sM
           (p_pi (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 X)) (p_pi (step05_p3_of_p4 Xhat))
       - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R
           (p_w (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 Xhat))
       - (cmu * Fmu) * ytau * r_mutau M KB inv_sM
           (p_pi (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 X)) (p_mu (step05_p3_of_p4 Xhat)))
    + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB)
           (p_w (step05_p3_of_p4 Xhat)) (p_w (step05_p3_of_p4 Xhat))
       - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB)
           (p_pi (step05_p3_of_p4 Xhat)) (p_pi (step05_p3_of_p4 Xhat))
       - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB)
           (p_mu (step05_p3_of_p4 Xhat)) (p_mu (step05_p3_of_p4 Xhat))
       - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB)
           (p_w (step05_p3_of_p4 Xhat)) (p_pi (step05_p3_of_p4 Xhat))
       - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB)
           (p_w (step05_p3_of_p4 Xhat)) (p_mu (step05_p3_of_p4 Xhat))
       - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB)
           (p_pi (step05_p3_of_p4 Xhat)) (p_mu (step05_p3_of_p4 Xhat)))
    /\
    sumN Bbatch (fun b =>
      sumN Bbatch (fun b' =>
        Kbatch b b' * (kc * Gw b) * (kc * Gw b'))) =
      kc ^ 2 * sumN Bbatch (fun b =>
        sumN Bbatch (fun b' => Kbatch b b' * Gw b * Gw b'))
    /\
    sumN Bbatch (fun b =>
      sumN Bbatch (fun b' =>
        Kbatch b b' * (kc * Gw b) * (ka * Gpi b'))) =
      kc * ka * sumN Bbatch (fun b =>
        sumN Bbatch (fun b' => Kbatch b b' * Gw b * Gpi b'))
    /\
    sumN Bbatch (fun b =>
      sumN Bbatch (fun b' =>
        Kbatch b b' * (ka * Gpi b) * (ka * Gpi b'))) =
      ka ^ 2 * sumN Bbatch (fun b =>
        sumN Bbatch (fun b' => Kbatch b b' * Gpi b * Gpi b'))
    /\
    step05_h_eta eta_f (step05_eps_f i_sp f_s f_sp gamma_eta rho) ^ 2 =
      eta_f ^ 2 * ((i_sp - f_sp) ^ 2 + 2 * gamma_eta * rho * f_s * (i_sp - f_sp) +
        gamma_eta ^ 2 * rho ^ 2 * f_s ^ 2)
    /\
    step05_h_w eta_w kc rho dlt * step05_h_eta eta_f (step05_eps_f i_sp f_s f_sp gamma_eta rho) =
      eta_w * eta_f * (kc * rho * dlt * (i_sp - f_sp) + gamma_eta * kc * rho ^ 2 * dlt * f_s)
    /\
    step05_h_pi eta_pi sig_pi2 ka rho dlt R_act * step05_h_eta eta_f (step05_eps_f i_sp f_s f_sp gamma_eta rho) =
      eta_pi * eta_f / sig_pi2 * (ka * rho * dlt * R_act * (i_sp - f_sp) +
        gamma_eta * ka * rho ^ 2 * dlt * R_act * f_s)) /\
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
    S_traj_single_exponent cw cpi cmu
      (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
  sumN B (fun b =>
    S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma
      cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec),
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
  (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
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
       + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
   forall s : nat,
     inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN N (fun t => Phi t j * c t)))
     = sumN N (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (N M D4 : nat) (Xn Xnext Xhat Drift xi_step : Param4),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (let detH := Hdd * Htt - Hdt ^ 2 in
     let aD := (Htt * uD - Hdt * utau) / detH in
     let atau := (- Hdt * uD + Hdd * utau) / detH in
     ((- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
                    - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
       - (1 / 2) * (uD * aD + utau * atau)
       = - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2))
      /\ (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau
          = yD * uD + ytau * utau)
      /\ (- (1 / 2) * (uD * aD + utau * atau)
          = - (1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))))
    /\
    (dot4 N M D4 Xhat
       {| p4_w := fun j => p4_w Xnext j - p4_w Xn j;
          p4_pi := fun j => p4_pi Xnext j - p4_pi Xn j;
          p4_mu := fun j => p4_mu Xnext j - p4_mu Xn j;
          p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
     - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step =
     dot4 N M D4 Xhat
       {| p4_w := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
          p4_pi := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
          p4_mu := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
          p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |})) /\
  (forall (sig_pi sig_mu tau xi : R)
         (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2 in
    ((- (xi ^ 2) / 2 +
        2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2)
      = - (h / (2 * sig_pi ^ 2)) *
            (xi + (2 * sig_mu / h) * tau) ^ 2 + (tau ^ 2) / h) /\
     (let E := BSN_E Omega B2 in
      let Z1 := BSN_Z1 Omega B2 in
      let Z2 := BSN_Z2 Omega B2 in
      let tauW := fun w => mtau + s_t * Z1 w in
      let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
      let v_tau := s_t ^ 2 in
      let c_Dt := a_d * s_t in
      let v_D := a_d ^ 2 + b_d ^ 2 in
      E_val Omega E Delta = mD /\
      E_val Omega E tauW = mtau /\
      E_val Omega E (fun w => Delta w * tauW w) = mD * mtau + c_Dt /\
      E_val Omega E (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D /\
      E_val Omega E (fun w => (Delta w) ^ 2 * tauW w) =
        (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt /\
      E_val Omega E (fun w => (Delta w) ^ 2 * (tauW w) ^ 2) =
        (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) +
        4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2))) /\
  (forall (D30 B30 : nat) (P30 A30 Q1_30 : Mat) (bbar30 : Vec) (i30 k30 : nat)
         (D45 : nat) (P45 A45 Sigma45 : Mat) (i45 k45 : nat)
         (S32 N32 : nat) (inv_N32 : R) (Phi32 M1_32 M2_32 : Mat)
         (S34 : nat) (p0_34 p1_34 : Vec) (mu0_34 mu1_34 : nat -> Vec)
         (W0_34 W1_34 : nat -> Mat) (i34 k34 : nat)
         (B37 : nat) (c_start37 : Vec) (h_step37 : nat -> Vec) (i37 j37 : nat),
  (0 < B30)%nat ->
  (i30 < D30)%nat ->
  (k30 < D30)%nat ->
  (forall r s, (r < D30)%nat -> (s < D30)%nat -> P30 r s = P30 s r) ->
  (i45 < D45)%nat ->
  (k45 < D45)%nat ->
  (forall r s, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
  (forall r s, (r < D45)%nat -> (s < D45)%nat -> Sigma45 r s = Sigma45 s r) ->
  sumN S34 (fun s => p0_34 s + p1_34 s) = 1 ->
  (let B_r := INR B30 in
   let R_mat := mat_mul D30 P30 (mat_trans A30) in
   let APA := mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) in
   let bbT := mat_outer bbar30 bbar30 in
   let I_p_A := mat_add mat_id A30 in
   let D_eff := fun r s => (1 / B_r) * (Q1_30 r s - bbT r s - APA r s) in
   (P30 i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 +
      (1 / B_r) * (Q1_30 i30 k30 - bbT i30 k30) +
      ((B_r - 1) / B_r) * APA i30 k30 =
    mat_mul D30 (mat_mul D30 I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30) /\
   (B30 = 1%nat ->
    mat_mul D30 (mat_mul D30 I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30 =
    P30 i30 k30 + mat_mul D30 P30 (mat_trans A30) i30 k30 +
    mat_mul D30 A30 P30 i30 k30 + Q1_30 i30 k30 - bbT i30 k30))
  /\
  (let P_next := mat_add (mat_mul D45 (mat_mul D45 A45 P45) (mat_trans A45)) Sigma45 in
   mat_trans P_next i45 k45 = P_next i45 k45)
  /\
  (let P1 := span_cov S32 N32 inv_N32 Phi32 M1_32 in
   let P2 := span_cov S32 N32 inv_N32 Phi32 M2_32 in
   let K := gram_from_Phi N32 inv_N32 Phi32 in
   frob_inner N32 P1 P2 =
   sumN S32 (fun s1 =>
     sumN S32 (fun s2 =>
       sumN S32 (fun t1 =>
         sumN S32 (fun t2 =>
           K s1 t1 * M1_32 s1 s2 * K s2 t2 * M2_32 t1 t2)))))
  /\
  (let cbar := fun r => sumN S34 (fun s => p0_34 s * mu0_34 s r + p1_34 s * mu1_34 s r) in
   sumN S34 (fun s => p0_34 s * (W0_34 s i34 k34 + mu0_34 s i34 * mu0_34 s k34) +
                     p1_34 s * (W1_34 s i34 k34 + mu1_34 s i34 * mu1_34 s k34)) -
   cbar i34 * cbar k34 =
   sumN S34 (fun s => p0_34 s * (W0_34 s i34 k34 + (mu0_34 s i34 - cbar i34) * (mu0_34 s k34 - cbar k34)) +
                     p1_34 s * (W1_34 s i34 k34 + (mu1_34 s i34 - cbar i34) * (mu1_34 s k34 - cbar k34))))
  /\
  (let C_B := acc_prefix B37 h_step37 in
   (c_start37 i37 + C_B i37) * (c_start37 j37 + C_B j37) =
   c_start37 i37 * c_start37 j37 + c_start37 i37 * C_B j37 +
   C_B i37 * c_start37 j37 +
   sumN B37 (fun k =>
     acc_prefix k h_step37 i37 * h_step37 k j37 +
     h_step37 k i37 * acc_prefix k h_step37 j37 +
     h_step37 k i37 * h_step37 k j37))).
Proof.
  exact (conj (@v0153_step01_fgf_and_rho_identity)
    (conj (@v0153_step02_dirac_embedding_and_td_decomp)
    (conj (@v0153_step03_multi_iteration_fourier_split)
    (conj (@v0153_step04_gaussian_bilinear_expansion)
    (conj (@v0153_step05_grouped_order_parameters)
    (conj (@v0153_step06_macro_action_three_part_split)
    (conj (@v0153_step07_causal_saddle_reduction)
    (conj (@v0153_step08_dual_hst_and_langevin_grouping)
    (conj (@v0153_step09_tilted_gaussian_and_wick_moments)
    (@v0153_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
