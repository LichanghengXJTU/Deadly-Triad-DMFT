From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0229Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0229_step01_fgf_and_rho_identity.
Check @v0229_step02_dirac_embedding_and_td_decomp.
Check @v0229_step03_multi_iteration_fourier_split.
Check @v0229_step04_gaussian_bilinear_expansion.
Check @v0229_step05_grouped_order_parameters.
Check @v0229_step06_macro_action_three_part_split.
Check @v0229_step07_causal_saddle_reduction.
Check @v0229_step08_dual_hst_and_langevin_grouping.
Check @v0229_step09_tilted_gaussian_and_wick_moments.
Check @v0229_step10_closed_macro_evolution_and_symmetry.

Theorem v0229_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M D4 : nat)
         (X_traj : Omega -> nat -> Param4)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
      sumN S_cnt p_cur) /\
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M Bbatch : nat) (gamma : R)
         (phi psi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (P : Param4)
         (etaw etapi etaf etamu rho kc ka Delta Ract sigpi2 iCur fnext phis psis phisp theta_pi theta_mu : R),
  0 < INR N ->
  0 < INR M ->
  0 < INR Bbatch ->
  0 < sigpi2 ->
  (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
  (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
  ((etaw / (INR Bbatch * sqrt (INR N))) *
       dot N (p4_w P) (fun j => (rho * kc * Delta * phis) * phi s j) =
     (etaw / (sqrt (INR Bbatch) * sqrt (INR N))) *
       dot N (p4_w P) (fun j => (rho * kc * Delta * phis) * phi s j) / sqrt (INR Bbatch)) /\
  ((etapi / (INR Bbatch * sqrt (INR M))) *
       dot M (p4_pi P) (fun j => (rho * ka * Delta * Ract * psis / sigpi2) * psi s j) =
     (etapi / (sqrt (INR Bbatch) * sqrt (INR M))) *
       dot M (p4_pi P) (fun j => (rho * ka * Delta * Ract * psis / sigpi2) * psi s j) / sqrt (INR Bbatch)) /\
  ((etaf / (INR Bbatch * sqrt (INR M))) *
       dot M (p4_aux P) (fun j => (iCur + gamma * rho * ka - fnext) * phisp * psi s_next j) =
     (etaf / (sqrt (INR Bbatch) * sqrt (INR M))) *
       dot M (p4_aux P) (fun j => (iCur + gamma * rho * ka - fnext) * phisp * psi s_next j) / sqrt (INR Bbatch)) /\
  (etamu * (theta_pi - theta_mu) * dot N (p4_mu P) (psi s) =
     dot N (p4_mu P) (fun j => etamu * (theta_pi - theta_mu) * psi s j))) /\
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
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (K : Mat) (J : Vec),
    (forall i j : nat, K i j = K j i) ->
    (- (1 / 2) *
       sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) * step04_quad4 K J
       = - (1 / 2) *
          (K 0%nat 0%nat * J 0%nat * J 0%nat
           + K 1%nat 1%nat * J 1%nat * J 1%nat
           + K 2%nat 2%nat * J 2%nat * J 2%nat
           + K 3%nat 3%nat * J 3%nat * J 3%nat
           + 2 * (K 0%nat 1%nat * J 0%nat * J 1%nat
                  + K 0%nat 2%nat * J 0%nat * J 2%nat
                  + K 0%nat 3%nat * J 0%nat * J 3%nat
                  + K 1%nat 2%nat * J 1%nat * J 2%nat
                  + K 1%nat 3%nat * J 1%nat * J 3%nat
                  + K 2%nat 3%nat * J 2%nat * J 3%nat)))) /\
  (forall (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3)
  (Bsz : nat) (K : nat -> nat -> R) (Gw Gp : nat -> R) (kc ka : R)
  (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act
     i_sp f_s f_sp gamma_eta : R)
  (Hsig : sig_pi2 <> 0),
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
     step05_eq11_rhs N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)
  /\
  ((sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * (kc * Gw r) * (kc * Gw r'))) =
       kc ^ 2 * sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * Gw r * Gw r')))
   /\
   (sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * (kc * Gw r) * (ka * Gp r'))) =
       (kc * ka) * sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * Gw r * Gp r')))
   /\
   (sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * (ka * Gp r) * (ka * Gp r'))) =
       ka ^ 2 * sumN Bsz (fun r => sumN Bsz (fun r' => K r r' * Gp r * Gp r'))))
  /\
  (let eps_f := (i_sp - f_sp) + gamma_eta * rho * f_s in
   let h_w := eta_w * kc_v * rho * delta in
   let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
   let h_eta := eta_f * eps_f in
   (h_eta ^ 2 =
      (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma_eta * rho * f_s * (i_sp - f_sp)
                     + (gamma_eta ^ 2) * (rho ^ 2) * (f_s ^ 2)))
   /\
   (h_w * h_eta =
      (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp)
                         + gamma_eta * kc_v * (rho ^ 2) * delta * f_s))
   /\
   (h_pi * h_eta =
      (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp)
                                    + gamma_eta * ka_v * (rho ^ 2) * delta * R_act * f_s)))) /\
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
  (forall (N M Sdim : nat)
         (KB : KernelBlocks)
         (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (Phi Psi : Mat) (cw_vec cpi_vec : Vec)
         (Bbatch LH0 dLH LU0 dLU LQ0 dLQ Hval Uval Qval hval rval KinFix Fsq : R),
  S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
  (forall s : nat,
     inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cw_vec t)))
     = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw_vec t)) /\
  (forall s : nat,
     inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cpi_vec t)))
     = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpi_vec t)) /\
  (forall t : R,
     ( (Bbatch / 2) * (LH0 + dLH * t) * Hval
       + Bbatch * (LU0 + dLU * t) * Uval
       + (Bbatch / 2) * (LQ0 + dLQ * t) * Qval
       - (Bbatch / 2) * (LH0 + dLH * t) * hval
       - Bbatch * (LU0 + dLU * t) * rval
       + (KinFix - (Bbatch / 2) * (LQ0 + dLQ * t) * Fsq) )
     =
     ( (Bbatch / 2) * LH0 * Hval
       + Bbatch * LU0 * Uval
       + (Bbatch / 2) * LQ0 * Qval
       - (Bbatch / 2) * LH0 * hval
       - Bbatch * LU0 * rval
       + (KinFix - (Bbatch / 2) * LQ0 * Fsq)
       + ( (Bbatch / 2) * dLH * (Hval - hval)
           + Bbatch * dLU * (Uval - rval)
           + (Bbatch / 2) * dLQ * (Qval - Fsq) ) * t ) )) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R),
  (let detH := Hdd * Htt - Hdt ^ 2 in
   detH <> 0 ->
   let aD := (Htt * uD - Hdt * utau) / detH in
   let atau := (- Hdt * uD + Hdd * utau) / detH in
   ((- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
                  (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2)) -
     (1 / 2) * (uD * aD + utau * atau) =
      - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
    (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
     yD * uD + ytau * utau) /\
    (- (1 / 2) * (uD * aD + utau * atau) =
     - (1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))) /\
  (forall (N M D4 : nat) (Xn Xnext Xhat Drift xi_step : Param4),
   dot4 N M D4 Xhat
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
  (forall (sig_pi sig_mu tau_v xi : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    forall (Omega : Type) (B2 : BiStdNormal Omega)
           (mD mtau s_t a_d b_d : R),
      (let h := 2 * sig_mu ^ 2 - sig_pi ^ 2 in
         (- (xi ^ 2) / 2 +
          2 * (- ((tau_v + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + xi ^ 2 / 2) =
          - (h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau_v) ^ 2 +
          tau_v ^ 2 / h) /\
         (2 * 1 ^ 2 - (4 / 5) ^ 2 = 34 / 25 /\
          (2 * 1 ^ 2 - (4 / 5) ^ 2) / 2 = 17 / 25))
      /\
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
  (forall
    (D30 B30 : nat) (P30 A30 Q130 : Mat) (bbar30 : Vec) (i30 k30 : nat)
    (D45 : nat) (P45 A_dyn Sigma_step : Mat) (i45 k45 : nat)
    (S32 N32 : nat) (inv_N32 : R) (Phi32 M132 M232 : Mat)
    (S34 : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
    (W0 W1 : nat -> Mat) (i34 k34 : nat)
    (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat),
    (0 < B30)%nat ->
    (i30 < D30)%nat ->
    (k30 < D30)%nat ->
    (forall r s, (r < D30)%nat -> (s < D30)%nat -> P30 r s = P30 s r) ->
    (i45 < D45)%nat ->
    (k45 < D45)%nat ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
    (forall r s, (r < D45)%nat -> (s < D45)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S34 (fun s => p0 s + p1 s) = 1 ->
    (
      let B_r := INR B30 in
      let R_mat := mat_mul D30 P30 (mat_trans A30) in
      let APA := mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) in
      let bbT := mat_outer bbar30 bbar30 in
      let I_p_A := mat_add mat_id A30 in
      let D_eff := fun r s => (1 / B_r) * (Q130 r s - bbT r s - APA r s) in
      (
        P30 i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 +
        (1 / B_r) * (Q130 i30 k30 - bbT i30 k30) +
        ((B_r - 1) / B_r) * APA i30 k30 =
        mat_mul D30 (mat_mul D30 I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30
      ) /\
      (
        B30 = 1%nat ->
        mat_mul D30 (mat_mul D30 I_p_A P30) (mat_trans I_p_A) i30 k30 + D_eff i30 k30 =
        P30 i30 k30 + mat_mul D30 P30 (mat_trans A30) i30 k30 +
        mat_mul D30 A30 P30 i30 k30 + Q130 i30 k30 - bbT i30 k30
      )
    ) /\
    (
      let P_next := mat_add (mat_mul D45 (mat_mul D45 A_dyn P45) (mat_trans A_dyn)) Sigma_step in
      mat_trans P_next i45 k45 = P_next i45 k45
    ) /\
    (
      let P1 := span_cov S32 N32 inv_N32 Phi32 M132 in
      let P2 := span_cov S32 N32 inv_N32 Phi32 M232 in
      let K := gram_from_Phi N32 inv_N32 Phi32 in
      frob_inner N32 P1 P2 =
      sumN S32 (fun s1 =>
        sumN S32 (fun s2 =>
          sumN S32 (fun t1 =>
            sumN S32 (fun t2 =>
              K s1 t1 * M132 s1 s2 * K s2 t2 * M232 t1 t2))))
    ) /\
    (
      let cbar := fun r => sumN S34 (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
      sumN S34 (fun s =>
        p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) +
        p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) -
      cbar i34 * cbar k34 =
      sumN S34 (fun s =>
        p0 s * (W0 s i34 k34 + (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) +
        p1 s * (W1 s i34 k34 + (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34)))
    ) /\
    (
      let C_B := acc_prefix B37 h_step in
      (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
      c_start i37 * c_start j37 +
      c_start i37 * C_B j37 +
      C_B i37 * c_start j37 +
      sumN B37 (fun k =>
        acc_prefix k h_step i37 * h_step k j37 +
        h_step k i37 * acc_prefix k h_step j37 +
        h_step k i37 * h_step k j37)
    )).
Proof.
  exact (conj (@v0229_step01_fgf_and_rho_identity)
    (conj (@v0229_step02_dirac_embedding_and_td_decomp)
    (conj (@v0229_step03_multi_iteration_fourier_split)
    (conj (@v0229_step04_gaussian_bilinear_expansion)
    (conj (@v0229_step05_grouped_order_parameters)
    (conj (@v0229_step06_macro_action_three_part_split)
    (conj (@v0229_step07_causal_saddle_reduction)
    (conj (@v0229_step08_dual_hst_and_langevin_grouping)
    (conj (@v0229_step09_tilted_gaussian_and_wick_moments)
    (@v0229_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
