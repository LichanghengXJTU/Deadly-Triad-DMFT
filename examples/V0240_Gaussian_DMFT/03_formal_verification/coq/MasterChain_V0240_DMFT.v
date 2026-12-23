From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0240Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0240_step01_fgf_and_rho_identity.
Check @v0240_step02_dirac_embedding_and_td_decomp.
Check @v0240_step03_multi_iteration_fourier_split.
Check @v0240_step04_gaussian_bilinear_expansion.
Check @v0240_step05_grouped_order_parameters.
Check @v0240_step06_macro_action_three_part_split.
Check @v0240_step07_causal_saddle_reduction.
Check @v0240_step08_dual_hst_and_langevin_grouping.
Check @v0240_step09_tilted_gaussian_and_wick_moments.
Check @v0240_step10_closed_macro_evolution_and_symmetry.

Theorem v0240_complete_dmft_derivation_certified :
  (forall (Omega : Type) (E : NormExpectation Omega)
         (L N M : nat) (X_traj : Omega -> nat -> Param3)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    0 < sig_pi -> 0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
      sumN S_cnt p_cur) /\
  (forall (N M : nat)
         (gamma eta_w eta_pi B sig_pi rho Delta R_act : R)
         (phi psi : nat -> Vec)
         (p : Param3)
         (w w_R : Vec) (s s_next : nat)
         (G : nat -> nat -> R) (next_state : nat -> nat),
      0 < INR N ->
      0 < INR M ->
      B <> 0 ->
      sig_pi <> 0 ->
      dirac_eval s (fun s1 => dirac_eval (next_state s1) (fun s2 => G s1 s2))
        = G s (next_state s) /\
      (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = / sqrt (INR N) *
            (dot N (fun j => w_R j - w j) (phi s) +
             gamma * dot N w (phi s_next))) /\
      (eta_w / (B * sqrt (INR N)) *
          (B * sumN N (fun j => phi s j * p_w p j))
        = eta_w / sqrt (INR N) *
            sumN N (fun j => phi s j * p_w p j)) /\
      (sumN N (fun j => rho * Delta * phi s j * p_w p j)
        = rho * Delta * sumN N (fun j => phi s j * p_w p j)) /\
      (eta_pi / (B * sqrt (INR M)) *
          sumN M (fun j =>
            force_pi sig_pi rho Delta R_act * (psi s j * p_pi p j))
        = eta_pi * (rho * Delta * R_act) /
            (B * sqrt (INR M) * sig_pi ^ 2) *
          sumN M (fun j => psi s j * p_pi p j)) /\
      (sumN N (fun j =>
          rho * Delta * phi s j * p_w p j +
          force_pi sig_pi rho Delta R_act * psi s j * p_pi p j +
          0 * p_mu p j)
        = sumN N (fun j => rho * Delta * phi s j * p_w p j) +
          sumN N (fun j =>
            force_pi sig_pi rho Delta R_act * psi s j * p_pi p j)) /\
      (force_pi sig_pi rho Delta R_act * sig_pi ^ 2 = rho * Delta * R_act)) /\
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
  (forall (D K_dim : nat) (L_mat : nat -> nat -> R) (q J : Vec)
         (K : nat -> nat -> R),
    K 1%nat 0%nat = K 0%nat 1%nat ->
    K 2%nat 0%nat = K 0%nat 2%nat ->
    K 2%nat 1%nat = K 1%nat 2%nat ->
    ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) * dot 3%nat J (fun i => sumN 3%nat (fun j => K i j * J j))
      = - (1 / 2) *
          ( K 0%nat 0%nat * J 0%nat ^ 2%nat
            + K 1%nat 1%nat * J 1%nat ^ 2%nat
            + K 2%nat 2%nat * J 2%nat ^ 2%nat
            + 2 * K 0%nat 1%nat * J 0%nat * J 1%nat
            + 2 * K 0%nat 2%nat * J 0%nat * J 2%nat
            + 2 * K 1%nat 2%nat * J 1%nat * J 2%nat ) )) /\
  (forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3)
         (B : nat) (Qww Qwp Qpp kc ka : R) (Gw Gp : nat -> R),
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      ((- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X)
        - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X)
        - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
     + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
        - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
        - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
        - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
        - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
        - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
     + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
        - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
        - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
        - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
        - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
        - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
    sumN B (fun b => Qww * (kc * Gw b)^2
                   + 2 * Qwp * (kc * Gw b) * (ka * Gp b)
                   + Qpp * (ka * Gp b)^2) =
    sumN B (fun b => kc^2 * Qww * (Gw b)^2
                   + 2 * (kc * ka) * Qwp * (Gw b * Gp b)
                   + ka^2 * Qpp * (Gp b)^2)) /\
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
  (forall (N M Sdim : nat) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
  (LUwd LUwt LUpd LUpt LUmd LUmt : R)
  (w_R : Vec) (X Xhat : Param3)
  (Phi : Mat) (cvec : Vec),
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm in
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt in
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
    - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
  S_collective_pair B_r OP0 L0 = 0 /\
  S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
    - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) +
              LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) +
              LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) +
              LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) +
              LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) +
              LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
    - (1 / 2) * (kw ^ 2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) +
                 kpi ^ 2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) +
                 kmu ^ 2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) +
                 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) +
                 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) +
                 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
  (forall s : nat,
     inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cvec t)))
     = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cvec t))) /\
  (forall (Hdd Hdt Htt uD utau : R),
  let det := Hdd * Htt - Hdt ^ 2 in
  det <> 0 ->
  forall (N M : nat) (Xn Xnext Xhat Drift xi_step : Param3),
  dot3 N M Xhat {| p_w := fun j => p_w Xnext j - p_w Xn j;
                    p_pi := fun j => p_pi Xnext j - p_pi Xn j;
                    p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
  - dot3 N M Xhat Drift - dot3 N M Xhat xi_step
  + (- (1 / 2) * (uD * ((Htt * uD - Hdt * utau) / det)
                   + utau * ((- Hdt * uD + Hdd * utau) / det)))
  =
  dot3 N M Xhat {| p_w := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
                    p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
                    p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |}
  + (- (1 / (2 * det)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) /\
  (forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 ->
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2 in
    h <> 0 ->
    ((- (xi ^ 2) / 2 +
        2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2) =
        - (h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 +
          (tau ^ 2) / h) /\
       (2 * 1 ^ 2 - (4 / 5) ^ 2 = 34 / 25 /\
        (2 * 1 ^ 2 - (4 / 5) ^ 2) / 2 = 17 / 25)) /\
    (forall (Omega : Type) (B2 : BiStdNormal Omega)
            (mD mtau s_t a_d b_d : R),
       let E := BSN_E Omega B2 in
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
  (forall
    (D30 B30 : nat) (P30 A30 Q1_30 : Mat) (bbar30 : Vec) (i30 k30 : nat)
    (D45 : nat) (P45 A_dyn Sigma_step : Mat) (i45 k45 : nat)
    (S34 : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
    (W0 W1 : nat -> Mat) (i34 k34 : nat)
    (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat)
    (S32 N32 : nat) (inv_N32 : R) (Phi32 M1_32 M2_32 : Mat),
    (0 < B30)%nat ->
    (i30 < D30)%nat ->
    (k30 < D30)%nat ->
    (forall r s, (r < D30)%nat -> (s < D30)%nat -> P30 r s = P30 s r) ->
    (i45 < D45)%nat ->
    (k45 < D45)%nat ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S34 (fun s => p0 s + p1 s) = 1 ->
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
        mat_mul D30 A30 P30 i30 k30 + Q1_30 i30 k30 - bbT i30 k30)) /\
    (let P_next := mat_add (mat_mul D45 (mat_mul D45 A_dyn P45) (mat_trans A_dyn)) Sigma_step in
     mat_trans P_next i45 k45 = P_next i45 k45) /\
    (let cbar := fun r => sumN S34 (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S34 (fun s => p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) +
       p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) - cbar i34 * cbar k34 =
     sumN S34 (fun s => p0 s * (W0 s i34 k34 + (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) +
       p1 s * (W1 s i34 k34 + (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34)))) /\
    (let C_B := acc_prefix B37 h_step in
     (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
     c_start i37 * c_start j37 + c_start i37 * C_B j37 + C_B i37 * c_start j37 +
     sumN B37 (fun k => acc_prefix k h_step i37 * h_step k j37 +
       h_step k i37 * acc_prefix k h_step j37 + h_step k i37 * h_step k j37)) /\
    (let P1 := span_cov S32 N32 inv_N32 Phi32 M1_32 in
     let P2 := span_cov S32 N32 inv_N32 Phi32 M2_32 in
     let K := gram_from_Phi N32 inv_N32 Phi32 in
     frob_inner N32 P1 P2 =
     sumN S32 (fun s1 => sumN S32 (fun s2 => sumN S32 (fun t1 => sumN S32 (fun t2 =>
       K s1 t1 * M1_32 s1 s2 * K s2 t2 * M2_32 t1 t2)))))).
Proof.
  exact (conj (@v0240_step01_fgf_and_rho_identity)
    (conj (@v0240_step02_dirac_embedding_and_td_decomp)
    (conj (@v0240_step03_multi_iteration_fourier_split)
    (conj (@v0240_step04_gaussian_bilinear_expansion)
    (conj (@v0240_step05_grouped_order_parameters)
    (conj (@v0240_step06_macro_action_three_part_split)
    (conj (@v0240_step07_causal_saddle_reduction)
    (conj (@v0240_step08_dual_hst_and_langevin_grouping)
    (conj (@v0240_step09_tilted_gaussian_and_wick_moments)
    (@v0240_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
