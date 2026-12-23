From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0136Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0136_step01_fgf_and_rho_identity.
Check @v0136_step02_dirac_embedding_and_td_decomp.
Check @v0136_step03_multi_iteration_fourier_split.
Check @v0136_step04_gaussian_bilinear_expansion.
Check @v0136_step05_grouped_order_parameters.
Check @v0136_step06_macro_action_three_part_split.
Check @v0136_step07_causal_saddle_reduction.
Check @v0136_step08_dual_hst_and_langevin_grouping.
Check @v0136_step09_tilted_gaussian_and_wick_moments.
Check @v0136_step10_closed_macro_evolution_and_symmetry.

Theorem v0136_complete_dmft_derivation_certified :
  (forall (Omega : Type) (E : NormExpectation Omega)
         (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (m_pi m_mu sig_pi sig_mu xi : R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    0 < sig_pi ->
    0 < sig_mu ->
    FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0 /\
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
       rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur)) /\
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2)
         (G : Y1 -> Y2 -> R)
         (N M : nat) (phi psi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (gamma sig_pi rho Delta R_act : R)
         (P : Param4) (eta_w eta_pi eta_eta eta_mu b_mu : R)
         (B : R) (n : nat)
         (i_val f_a f_a_next : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    ( dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) )
 /\ ( proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) )
 /\ ( (1 - eta_mu) ^ n * b_mu + dot M (p4_mu P) (psi s) / sqrt (INR M)
      - dot M (p4_pi P) (psi s) / sqrt (INR M)
      = (1 - eta_mu) ^ n * b_mu
        + (dot M (p4_mu P) (psi s) - dot M (p4_pi P) (psi s)) / sqrt (INR M) )
 /\ ( eta_w * (rho * Delta * dot N (p4_w P) (phi s)) / (B * sqrt (INR N))
      + eta_pi * (force_pi sig_pi rho Delta R_act * dot M (p4_pi P) (psi s)) / (B * sqrt (INR M))
      + eta_eta * ((i_val + gamma * rho * f_a - f_a_next) * dot M (p4_aux P) (psi s_next)) / (B * sqrt (INR M))
      =
      (eta_w / (B * sqrt (INR N))) * (rho * Delta * dot N (p4_w P) (phi s))
      + (eta_pi / (B * sqrt (INR M))) * (force_pi sig_pi rho Delta R_act * dot M (p4_pi P) (psi s))
      + (eta_eta / (B * sqrt (INR M))) * ((i_val + gamma * rho * f_a - f_a_next) * dot M (p4_aux P) (psi s_next)) )) /\
  (forall (L N M D4 B : nat) (gamma b_mu b_aux4 cw cpi cmu c4 : R)
         (phi psi feat4 : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param4) (aux_path : nat -> AuxFieldsB)
         (F4_path fl4_path fhat4_path : nat -> nat -> R)
         (s_of s_next_of s4_of : nat -> nat -> nat),
    sumN L
      (fun n =>
         S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
           (phi n) (psi n) (feat4 n) w_R
           (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)
           (F4_path n) (fl4_path n) (fhat4_path n)
           (s_of n) (s_next_of n) (s4_of n)) =
    sumN L
      (fun n =>
         S_kin_4sec_step N M D4 B b_mu b_aux4
           (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)
           (fl4_path n) (fhat4_path n)) +
    sumN L
      (fun n =>
         S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
           (phi n) (psi n) (feat4 n) w_R
           (X_path n) (Xhat_path n) (aux_path n)
           (F4_path n) (fhat4_path n)
           (s_of n) (s_next_of n) (s4_of n))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q J : Vec) (K : Mat),
    K 1%nat 0%nat = K 0%nat 1%nat ->
    K 2%nat 0%nat = K 0%nat 2%nat ->
    K 3%nat 0%nat = K 0%nat 3%nat ->
    K 2%nat 1%nat = K 1%nat 2%nat ->
    K 3%nat 1%nat = K 1%nat 3%nat ->
    K 3%nat 2%nat = K 2%nat 3%nat ->
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) /\
    (- (1 / 2) * dot 4%nat J (fun i => sumN 4%nat (fun j => K i j * J j)) =
     - (1 / 2) *
       (K 0%nat 0%nat * J 0%nat * J 0%nat +
        K 1%nat 1%nat * J 1%nat * J 1%nat +
        K 2%nat 2%nat * J 2%nat * J 2%nat +
        K 3%nat 3%nat * J 3%nat * J 3%nat +
        2 * K 0%nat 1%nat * J 0%nat * J 1%nat +
        2 * K 0%nat 2%nat * J 0%nat * J 2%nat +
        2 * K 0%nat 3%nat * J 0%nat * J 3%nat +
        2 * K 1%nat 2%nat * J 1%nat * J 2%nat +
        2 * K 1%nat 3%nat * J 1%nat * J 3%nat +
        2 * K 2%nat 3%nat * J 2%nat * J 3%nat))) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param4),
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
      (Step05_to3 X) (Step05_to3 Xhat) =
    Step05_SGA_grouped_rhs N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R
      (Step05_to3 X) (Step05_to3 Xhat)
    /\
    (forall (B : nat) (kc ka : R) (Gw Ga : nat -> R),
       sumN B (fun b => (kc * Gw b + ka * Ga b) ^ 2) =
       kc ^ 2 * sumN B (fun b => Gw b * Gw b) +
       2 * kc * ka * sumN B (fun b => Gw b * Ga b) +
       ka ^ 2 * sumN B (fun b => Ga b * Ga b))
    /\
    (forall (B : nat) (kc ka : R)
       (Gw Gpi Gmu Geta : nat -> R),
       sumN B (fun b =>
         (kc * Gw b + ka * Gpi b + kc * Gmu b + Geta b) ^ 2) =
       sumN B (fun b =>
         kc ^ 2 * (Gw b * Gw b) +
         ka ^ 2 * (Gpi b * Gpi b) +
         kc ^ 2 * (Gmu b * Gmu b) +
         (Geta b * Geta b) +
         2 * kc * ka * (Gw b * Gpi b) +
         2 * kc * kc * (Gw b * Gmu b) +
         2 * kc * (Gw b * Geta b) +
         2 * ka * kc * (Gpi b * Gmu b) +
         2 * ka * (Gpi b * Geta b) +
         2 * kc * (Gmu b * Geta b)))
    /\
    (forall (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp gamma_l : R),
       sig_pi2 <> 0 ->
       let eps_f := (i_sp - f_sp) + gamma_l * rho * f_s in
       let h_w := eta_w * kc_v * rho * delta in
       let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
       let h_eta := eta_f * eps_f in
       (h_eta ^ 2 =
          (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 +
            2 * gamma_l * rho * f_s * (i_sp - f_sp) +
            (gamma_l ^ 2) * (rho ^ 2) * (f_s ^ 2))) /\
       (h_w * h_eta =
          (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) +
            gamma_l * kc_v * (rho ^ 2) * delta * f_s)) /\
       (h_pi * h_eta =
          (eta_pi * eta_f / sig_pi2) *
            (ka_v * rho * delta * R_act * (i_sp - f_sp) +
             gamma_l * ka_v * (rho ^ 2) * delta * R_act * f_s)))) /\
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
      S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma
        cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3),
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
                 + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
  (forall Hdd Hdt Htt uD utau yD ytau : R,
  forall N M D4 : nat,
  forall Xn Xnext Xhat Drift xi_step : Param4,
  Hdd * Htt - Hdt ^ 2 <> 0 ->
  (let detH := Hdd * Htt - Hdt ^ 2 in
   let aD := (Htt * uD - Hdt * utau) / detH in
   let atau := (-Hdt * uD + Hdd * utau) / detH in
   (
     (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
        (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
       - (1 / 2) * (uD * aD + utau * atau) =
      - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
     (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) /\
     (- (1 / 2) * (uD * aD + utau * atau) =
      - (1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
   )) /\
  (dot4 N M D4 Xhat
     {| p4_w := fun j => p4_w Xnext j - p4_w Xn j;
        p4_pi := fun j => p4_pi Xnext j - p4_pi Xn j;
        p4_mu := fun j => p4_mu Xnext j - p4_mu Xn j;
        p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
   - dot4 N M D4 Xhat Drift
   - dot4 N M D4 Xhat xi_step =
   dot4 N M D4 Xhat
     {| p4_w := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
        p4_pi := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
        p4_mu := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
        p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |})) /\
  (forall (sig_pi sig_mu tau xi : R) (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    (- (xi ^ 2) / 2 +
     2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2) =
     - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
       (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
     tau ^ 2 / (2 * sig_mu ^ 2 - sig_pi ^ 2)) /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) = mD /\
     E_val Omega (BSN_E Omega B2)
       (fun w => mtau + s_t * BSN_Z1 Omega B2 w) = mtau /\
     E_val Omega (BSN_E Omega B2)
       (fun w =>
          (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) *
          (mtau + s_t * BSN_Z1 Omega B2 w)) =
       mD * mtau + a_d * s_t /\
     E_val Omega (BSN_E Omega B2)
       (fun w =>
          (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2) =
       mD ^ 2 + (a_d ^ 2 + b_d ^ 2) /\
     E_val Omega (BSN_E Omega B2)
       (fun w =>
          (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2 *
          (mtau + s_t * BSN_Z1 Omega B2 w)) =
       (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * mtau + 2 * mD * (a_d * s_t) /\
     E_val Omega (BSN_E Omega B2)
       (fun w =>
          (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2 *
          (mtau + s_t * BSN_Z1 Omega B2 w) ^ 2) =
       (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
       4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2)) /\
  (forall (D B30 : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat)
         (A_dyn Sigma_step : Mat)
         (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat)
         (S34 : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (j : nat)
         (HB : (0 < B30)%nat)
         (Hi : (i < D)%nat)
         (Hk : (k < D)%nat)
         (HP : forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r)
         (HSigma : forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r)
         (Hsum : sumN S34 (fun s => p0 s + p1 s) = 1),
    (
      P i k + mat_mul D P (mat_trans A) i k +
      mat_trans (mat_mul D P (mat_trans A)) i k +
      (1 / INR B30) * (Q1 i k - mat_outer bbar bbar i k) +
      ((INR B30 - 1) / INR B30) *
        (mat_mul D (mat_mul D A P) (mat_trans A) i k) =
      mat_mul D (mat_mul D (mat_add mat_id A) P)
        (mat_trans (mat_add mat_id A)) i k +
      (1 / INR B30) * (Q1 i k - mat_outer bbar bbar i k -
        mat_mul D (mat_mul D A P) (mat_trans A) i k)
    ) /\
    (
      B30 = 1%nat ->
      mat_mul D (mat_mul D (mat_add mat_id A) P)
        (mat_trans (mat_add mat_id A)) i k +
      (1 / INR B30) * (Q1 i k - mat_outer bbar bbar i k -
        mat_mul D (mat_mul D A P) (mat_trans A) i k) =
      P i k + mat_mul D P (mat_trans A) i k +
      mat_mul D A P i k + Q1 i k - mat_outer bbar bbar i k
    ) /\
    (
      mat_trans
        (mat_add
          (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
          Sigma_step) i k =
      (mat_add
         (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
         Sigma_step) i k
    ) /\
    (
      frob_inner N
        (span_cov S_cnt N inv_N Phi M1)
        (span_cov S_cnt N inv_N Phi M2) =
      sumN S_cnt (fun s1 =>
        sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 =>
            sumN S_cnt (fun t2 =>
              gram_from_Phi N inv_N Phi s1 t1 *
              M1 s1 s2 *
              gram_from_Phi N inv_N Phi s2 t2 *
              M2 t1 t2))))
    ) /\
    (
      sumN S34 (fun s =>
        p0 s * (W0 s i k + mu0 s i * mu0 s k) +
        p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
      ((sumN S34 (fun s => p0 s * mu0 s i + p1 s * mu1 s i)) *
       (sumN S34 (fun s => p0 s * mu0 s k + p1 s * mu1 s k)))
      =
      sumN S34 (fun s =>
        p0 s * (W0 s i k +
          (mu0 s i - sumN S34 (fun s => p0 s * mu0 s i + p1 s * mu1 s i)) *
          (mu0 s k - sumN S34 (fun s => p0 s * mu0 s k + p1 s * mu1 s k))) +
        p1 s * (W1 s i k +
          (mu1 s i - sumN S34 (fun s => p0 s * mu0 s i + p1 s * mu1 s i)) *
          (mu1 s k - sumN S34 (fun s => p0 s * mu0 s k + p1 s * mu1 s k))))
    ) /\
    (
      (c_start i + acc_prefix B37 h_step i) *
      (c_start j + acc_prefix B37 h_step j) =
      c_start i * c_start j +
      c_start i * acc_prefix B37 h_step j +
      acc_prefix B37 h_step i * c_start j +
      sumN B37 (fun k =>
        acc_prefix k h_step i * h_step k j +
        h_step k i * acc_prefix k h_step j +
        h_step k i * h_step k j)
    )).
Proof.
  exact (conj (@v0136_step01_fgf_and_rho_identity)
    (conj (@v0136_step02_dirac_embedding_and_td_decomp)
    (conj (@v0136_step03_multi_iteration_fourier_split)
    (conj (@v0136_step04_gaussian_bilinear_expansion)
    (conj (@v0136_step05_grouped_order_parameters)
    (conj (@v0136_step06_macro_action_three_part_split)
    (conj (@v0136_step07_causal_saddle_reduction)
    (conj (@v0136_step08_dual_hst_and_langevin_grouping)
    (conj (@v0136_step09_tilted_gaussian_and_wick_moments)
    (@v0136_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
