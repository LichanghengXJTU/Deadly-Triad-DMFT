From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0137Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0137_step01_fgf_and_rho_identity.
Check @v0137_step02_dirac_embedding_and_td_decomp.
Check @v0137_step03_multi_iteration_fourier_split.
Check @v0137_step04_gaussian_bilinear_expansion.
Check @v0137_step05_grouped_order_parameters.
Check @v0137_step06_macro_action_three_part_split.
Check @v0137_step07_causal_saddle_reduction.
Check @v0137_step08_dual_hst_and_langevin_grouping.
Check @v0137_step09_tilted_gaussian_and_wick_moments.
Check @v0137_step10_closed_macro_evolution_and_symmetry.

Theorem v0137_complete_dmft_derivation_certified :
  (forall (Omega : Type) (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3) (J : nat -> Param3)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    0 < sig_pi ->
    0 < sig_mu ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    ((forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
       sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
       sumN S_cnt p_cur)) /\
  (forall (N M : nat) (t1 : nat) (t2 : nat -> nat) (Gfun : nat -> nat -> R)
         (gamma eta_w eta_pi bscale sig_pi k_c rho delta r_act : R)
         (phi : nat -> Vec) (w w_R theta_pi psi : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < bscale ->
    sig_pi <> 0 ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => Gfun y1 y2)) =
       Gfun t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) /\
    (sqrt bscale * (sqrt bscale * (eta_w / (bscale * sqrt (INR N)))) *
       (k_c * rho * delta * dot N w (phi s)) +
     bscale * (eta_pi / (bscale * sqrt (INR M))) *
       (force_pi sig_pi rho delta r_act * dot M theta_pi psi) =
     eta_w * (k_c * rho * delta * dot N w (phi s)) / sqrt (INR N) +
     eta_pi * (force_pi sig_pi rho delta r_act * dot M theta_pi psi) /
       sqrt (INR M))) /\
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
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (KB : KernelBlocks) (J1 J2 : Vec),
    (- (1 / 2) * sumN K_dim (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q) /\
    (sumN D (fun i : nat => J1 i * sumN D (fun j : nat => (mat_pp KB i j + mat_p'p' KB i j + mat_ss KB i j) * J2 j)) =
     sumN D (fun i : nat => J1 i * sumN D (fun j : nat => mat_pp KB i j * J2 j)) +
     sumN D (fun i : nat => J1 i * sumN D (fun j : nat => mat_p'p' KB i j * J2 j)) +
     sumN D (fun i : nat => J1 i * sumN D (fun j : nat => mat_ss KB i j * J2 j)))) /\
  (forall (B : nat) (invB : R)
         (K Gw Gpi Gmu kc ka : Vec)
         (q00 q11 q22 q01 q02 q12 : R)
         (u00 u01 u10 u11 u20 u21 : R)
         (h00 h01 h11 : R)
         (X : Param3) (u : Vec),
    Step05_inner B invB K (fun b => kc b * Gw b) (fun b => kc b * Gw b)
      = invB * sumN B (fun b => K b * (kc b) ^ 2 * (Gw b) ^ 2) /\
    Step05_inner B invB K (fun b => ka b * Gpi b) (fun b => ka b * Gpi b)
      = invB * sumN B (fun b => K b * (ka b) ^ 2 * (Gpi b) ^ 2) /\
    Step05_inner B invB K (fun b => kc b * Gw b) (fun b => ka b * Gpi b)
      = invB * sumN B (fun b => K b * kc b * ka b * Gw b * Gpi b) /\
    (- (1 / 2)) *
      ( sumN 3%nat (fun a => sumN 3%nat (fun c =>
          Step05_Q3 q00 q11 q22 q01 q02 q12 a c * Step05_W3 X a * Step05_W3 X c))
        + 2 * sumN 3%nat (fun a => sumN 2%nat (fun v =>
          Step05_U32 u00 u01 u10 u11 u20 u21 a v * Step05_W3 X a * Step05_u2 u v))
        + sumN 2%nat (fun v => sumN 2%nat (fun w =>
          Step05_H2 h00 h01 h11 v w * Step05_u2 u v * Step05_u2 u w)) )
      = (- (1 / 2)) *
        ( q00 * p_w X 0%nat * p_w X 0%nat
          + q11 * p_pi X 0%nat * p_pi X 0%nat
          + q22 * p_mu X 0%nat * p_mu X 0%nat
          + 2 * q01 * p_w X 0%nat * p_pi X 0%nat
          + 2 * q02 * p_w X 0%nat * p_mu X 0%nat
          + 2 * q12 * p_pi X 0%nat * p_mu X 0%nat
          + 2 * (u00 * p_w X 0%nat * u 0%nat + u01 * p_w X 0%nat * u 1%nat
               + u10 * p_pi X 0%nat * u 0%nat + u11 * p_pi X 0%nat * u 1%nat
               + u20 * p_mu X 0%nat * u 0%nat + u21 * p_mu X 0%nat * u 1%nat)
          + (h00 * u 0%nat * u 0%nat + 2 * h01 * u 0%nat * u 1%nat + h11 * u 1%nat * u 1%nat) )) /\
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
    S_collective_pair B_r OP L + S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
    sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b => S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_w : Vec) (inv_sNk : R),
  (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
    = - (1 / 2) * (yD^2 * Hdd + 2 * yD * ytau * Hdt + ytau^2 * Htt)) /\
  (S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) /\
  (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
    = - B_r *
        (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat)
         + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
         + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat)
         + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
         + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat)
         + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) *
        (kw^2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat)
         + kpi^2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
         + kmu^2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
         + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
         + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat)
         + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
  (forall s : nat,
      inv_sNk * dot N (fun j => Phi s j)
        (fun j => inv_sNk * sumN Sdim (fun t => Phi t j * c_w t))
      = sumN Sdim (fun t => gram_from_Phi N (inv_sNk * inv_sNk) Phi s t * c_w t))) /\
  (forall (N M : nat)
         (Hdd Hdt Htt uD utau yD ytau : R)
         (Xn Xnext Xhat Drift xi_step : Param3),
    (let detH := Hdd * Htt - Hdt ^ 2 in
     (detH <> 0 ->
      let aD := (Htt * uD - Hdt * utau) / detH in
      let atau := (- Hdt * uD + Hdd * utau) / detH in
      (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
                    - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
       - (1 / 2) * (uD * aD + utau * atau) =
       - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2))
      /\
      (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
       yD * uD + ytau * utau)
      /\
      (- (1 / 2) * (uD * aD + utau * atau) =
       - (1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))))
    /\
    (dot3 N M Xhat
       {| p_w := fun j => p_w Xnext j - p_w Xn j;
          p_pi := fun j => p_pi Xnext j - p_pi Xn j;
          p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
     - dot3 N M Xhat Drift
     - dot3 N M Xhat xi_step =
     dot3 N M Xhat
       {| p_w := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
          p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
          p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |})) /\
  (forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 ->
    (let h := 2 * sig_mu ^ 2 - sig_pi ^ 2 in
       h <> 0 ->
       - (xi ^ 2) / 2 +
         2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) +
              (xi ^ 2) / 2) =
       - (h / (2 * sig_pi ^ 2)) *
           (xi + (2 * sig_mu / h) * tau) ^ 2 +
         (tau ^ 2) / h) /\
    (forall (Omega : Type) (B2 : BiStdNormal Omega)
            (mD mtau s_t a_d b_d : R),
       let E := BSN_E Omega B2 in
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
         (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) +
         4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2)) /\
  (forall
    (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat)
    (HB : (0 < B)%nat) (Hi : (i < D)%nat) (Hk : (k < D)%nat)
    (HP : forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r)
    (A_dyn Sigma_step : Mat)
    (HSig : forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r)
    (S_cnt : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat) (i34 k34 : nat)
    (Hsum : sumN S_cnt (fun s => p0 s + p1 s) = 1)
    (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat)
    (N32 : nat) (inv_N : R) (Phi M1 M2 : Mat),
    (let B_r := INR B in
     let R_mat := mat_mul D P (mat_trans A) in
     let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
     let bbT := mat_outer bbar bbar in
     let I_p_A := mat_add mat_id A in
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
     (P i k + R_mat i k + mat_trans R_mat i k + (1 / B_r) * (Q1 i k - bbT i k) + ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
     (B = 1%nat -> mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k + Q1 i k - bbT i k))
    /\
    (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
     mat_trans P_next i k = P_next i k)
    /\
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S_cnt (fun s => p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) + p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) - cbar i34 * cbar k34 =
     sumN S_cnt (fun s => p0 s * (W0 s i34 k34 + (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) + p1 s * (W1 s i34 k34 + (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34))))
    /\
    (let C_B := acc_prefix B37 h_step in
     (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
     c_start i37 * c_start j37 + c_start i37 * C_B j37 + C_B i37 * c_start j37 +
     sumN B37 (fun k0 => acc_prefix k0 h_step i37 * h_step k0 j37 + h_step k0 i37 * acc_prefix k0 h_step j37 + h_step k0 i37 * h_step k0 j37))
    /\
    (let P1 := span_cov S_cnt N32 inv_N Phi M1 in
     let P2 := span_cov S_cnt N32 inv_N Phi M2 in
     let K := gram_from_Phi N32 inv_N Phi in
     frob_inner N32 P1 P2 =
     sumN S_cnt (fun s1 => sumN S_cnt (fun s2 => sumN S_cnt (fun t1 => sumN S_cnt (fun t2 => K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))))).
Proof.
  exact (conj (@v0137_step01_fgf_and_rho_identity)
    (conj (@v0137_step02_dirac_embedding_and_td_decomp)
    (conj (@v0137_step03_multi_iteration_fourier_split)
    (conj (@v0137_step04_gaussian_bilinear_expansion)
    (conj (@v0137_step05_grouped_order_parameters)
    (conj (@v0137_step06_macro_action_three_part_split)
    (conj (@v0137_step07_causal_saddle_reduction)
    (conj (@v0137_step08_dual_hst_and_langevin_grouping)
    (conj (@v0137_step09_tilted_gaussian_and_wick_moments)
    (@v0137_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
