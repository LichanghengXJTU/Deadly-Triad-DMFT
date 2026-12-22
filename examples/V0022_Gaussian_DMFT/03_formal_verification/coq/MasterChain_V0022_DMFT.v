From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0022Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0022_step01_fgf_and_rho_identity.
Check @v0022_step02_dirac_embedding_and_td_decomp.
Check @v0022_step03_multi_iteration_fourier_split.
Check @v0022_step04_gaussian_bilinear_expansion.
Check @v0022_step05_grouped_order_parameters.
Check @v0022_step06_macro_action_three_part_split.
Check @v0022_step07_causal_saddle_reduction.
Check @v0022_step08_dual_hst_and_langevin_grouping.
Check @v0022_step09_tilted_gaussian_and_wick_moments.
Check @v0022_step10_closed_macro_evolution_and_symmetry.

Theorem v0022_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3)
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
         (B_r eta_w eta_pi sig_pi gamma kc rho Delta R_act : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat),
    0 < INR N ->
    0 < INR M ->
    0 < B_r ->
    sig_pi <> 0 ->
    (dirac_eval s
       (fun s1 => dirac_eval s_next
          (fun s2 => dot N (phi s1) (phi s2)))
       = dot N (phi s) (phi s_next))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
       = / sqrt (INR N) *
           (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)))
    /\
    ((eta_w / (B_r * sqrt (INR N))) *
        (kc * rho * Delta * proj_V N phi w s)
       = (sqrt B_r * (eta_w / (B_r * sqrt (INR N)))) *
           ((kc * rho * Delta * proj_V N phi w s) / sqrt B_r))
    /\
    ((eta_pi / (B_r * sqrt (INR M))) *
        force_pi sig_pi rho Delta R_act
       = (sqrt B_r * (eta_pi / (B_r * sqrt (INR M)))) *
           (force_pi sig_pi rho Delta R_act / sqrt B_r))) /\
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
        (X_path n) (X_path (S n)) (Xhat_path n) (J_path n)
        (aux_path n)) +
    sumN L (fun n =>
      S_feature_linear_step N M B gamma cw cpi cmu
        (phi n) (psi n) w_R
        (X_path n) (Xhat_path n) (aux_path n)
        (s_of n) (s_next_of n))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec) (J : Vec) (K : Mat),
    ( - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q )
    /\
    ( - (1 / 2) * sumN 3%nat (fun a => sumN 3%nat (fun b => K a b * J a * J b))
      = - (1 / 2) *
          (K 0%nat 0%nat * J 0%nat * J 0%nat +
           K 0%nat 1%nat * J 0%nat * J 1%nat +
           K 0%nat 2%nat * J 0%nat * J 2%nat +
           K 1%nat 0%nat * J 1%nat * J 0%nat +
           K 1%nat 1%nat * J 1%nat * J 1%nat +
           K 1%nat 2%nat * J 1%nat * J 2%nat +
           K 2%nat 0%nat * J 2%nat * J 0%nat +
           K 2%nat 1%nat * J 2%nat * J 1%nat +
           K 2%nat 2%nat * J 2%nat * J 2%nat) )) /\
  (forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM kc ka : R)
         (w_R : Vec) (X Xhat : Param3)
         (B : nat) (Gw Gpi Gmu : nat -> R),
  (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X)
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
  (sumN B (fun b =>
       (kc * Gw b) * (kc * Gw b)
     + 2 * (kc * Gw b) * (ka * Gpi b)
     + (ka * Gpi b) * (ka * Gpi b)
     + 2 * (kc * Gw b) * (ka * Gmu b)
     + 2 * (ka * Gpi b) * (ka * Gmu b)
     + (ka * Gmu b) * (ka * Gmu b))
   =
   kc^2 * sumN B (fun b => Gw b * Gw b)
   + 2 * (kc * ka) * sumN B (fun b => Gw b * Gpi b)
   + ka^2 * sumN B (fun b => Gpi b * Gpi b)
   + 2 * (kc * ka) * sumN B (fun b => Gw b * Gmu b)
   + 2 * (ka^2) * sumN B (fun b => Gpi b * Gmu b)
   + ka^2 * sumN B (fun b => Gmu b * Gmu b))) /\
  (forall (N M B : nat) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : R)
  (w_R : Vec) (X Xhat : Param3) (yD ytau Fw Fpi Fmu : nat -> R)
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
  (forall
    (Sdim N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec)
    (Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq : R),
      Step07_gateaux_lhs Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq =
        Step07_gateaux_rhs Bbatch dLH dLU dLQ Hobs Uobs Qobs hval rval Fsq
      /\ (forall s : nat,
           Step07_Vw_from_c Sdim N inv_sN Phi c s =
           Step07_Kphi_from_c Sdim N inv_sN Phi c s)
      /\ S_collective_pair B_r
           (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
           (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (N M : nat) (Xn Xnext Xhat Drift xi_step : Param3),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    (let detH := Hdd * Htt - Hdt ^ 2 in
     let aD := (Htt * uD - Hdt * utau) / detH in
     let atau := (- Hdt * uD + Hdd * utau) / detH in
     ((- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
                      (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2)) -
         (1 / 2) * (uD * aD + utau * atau) =
          - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
      (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
       yD * uD + ytau * utau) /\
      (- (1 / 2) * (uD * aD + utau * atau) =
       - (1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))))
    /\
    (dot3 N M Xhat
       {| p_w := fun j => p_w Xnext j - p_w Xn j;
          p_pi := fun j => p_pi Xnext j - p_pi Xn j;
          p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
     - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
     dot3 N M Xhat
       {| p_w := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
          p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
          p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |})) /\
  (forall (sig_pi sig_mu tau xi : R),
    sig_pi <> 0 ->
    2 * sig_mu ^ 2 - sig_pi ^ 2 <> 0 ->
    forall {Omega : Type} (B2 : BiStdNormal Omega)
      (mD mtau s_t a_d b_d : R),
      (- (xi ^ 2) / 2 +
         2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) +
              (xi ^ 2) / 2) =
       - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
           (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
         (tau ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2)) /\
      (E_val Omega (BSN_E Omega B2)
          (fun w => mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) = mD /\
       E_val Omega (BSN_E Omega B2)
          (fun w => mtau + s_t * BSN_Z1 Omega B2 w) = mtau /\
       E_val Omega (BSN_E Omega B2)
          (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) *
                    (mtau + s_t * BSN_Z1 Omega B2 w)) =
         mD * mtau + a_d * s_t /\
       E_val Omega (BSN_E Omega B2)
          (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2) =
         mD ^ 2 + (a_d ^ 2 + b_d ^ 2) /\
       E_val Omega (BSN_E Omega B2)
          (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2 *
                    (mtau + s_t * BSN_Z1 Omega B2 w)) =
         (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * mtau + 2 * mD * (a_d * s_t) /\
       E_val Omega (BSN_E Omega B2)
          (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2 *
                    (mtau + s_t * BSN_Z1 Omega B2 w) ^ 2) =
         (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
         4 * mD * mtau * (a_d * s_t) + 2 * (a_d * s_t) ^ 2)) /\
  (forall (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat)
         (A_dyn Sigma_step : Mat) (j l : nat)
         (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat)
         (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
         (B_bridge : nat) (c_start : Vec) (h_step : nat -> Vec) (u v : nat),
    (0 < B)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    (j < D)%nat ->
    (l < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (let B_r := INR B in
     let R_mat := mat_mul D P (mat_trans A) in
     let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
     let bbT := mat_outer bbar bbar in
     let I_p_A := mat_add mat_id A in
     let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
     (P i k + R_mat i k + mat_trans R_mat i k +
        (1 / B_r) * (Q1 i k - bbT i k) +
        ((B_r - 1) / B_r) * APA i k =
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k) /\
     (B = 1%nat ->
      mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i k + D_eff i k =
      P i k + mat_mul D P (mat_trans A) i k + mat_mul D A P i k +
      Q1 i k - bbT i k))
    /\
    (let P_next := mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn)) Sigma_step in
     mat_trans P_next j l = P_next j l)
    /\
    (let P1 := span_cov S_cnt N inv_N Phi M1 in
     let P2 := span_cov S_cnt N inv_N Phi M2 in
     let K := gram_from_Phi N inv_N Phi in
     frob_inner N P1 P2 =
     sumN S_cnt (fun s1 =>
       sumN S_cnt (fun s2 =>
         sumN S_cnt (fun t1 =>
           sumN S_cnt (fun t2 =>
             K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))))
    /\
    (let cbar := fun r => sumN S_cnt (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
     sumN S_cnt (fun s =>
       p0 s * (W0 s i k + mu0 s i * mu0 s k) +
       p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
     cbar i * cbar k =
     sumN S_cnt (fun s =>
       p0 s * (W0 s i k + (mu0 s i - cbar i) * (mu0 s k - cbar k)) +
       p1 s * (W1 s i k + (mu1 s i - cbar i) * (mu1 s k - cbar k))))
    /\
    (let C_B := acc_prefix B_bridge h_step in
     (c_start u + C_B u) * (c_start v + C_B v) =
     c_start u * c_start v + c_start u * C_B v + C_B u * c_start v +
     sumN B_bridge (fun m =>
       acc_prefix m h_step u * h_step m v +
       h_step m u * acc_prefix m h_step v +
       h_step m u * h_step m v))).
Proof.
  exact (conj (@v0022_step01_fgf_and_rho_identity)
    (conj (@v0022_step02_dirac_embedding_and_td_decomp)
    (conj (@v0022_step03_multi_iteration_fourier_split)
    (conj (@v0022_step04_gaussian_bilinear_expansion)
    (conj (@v0022_step05_grouped_order_parameters)
    (conj (@v0022_step06_macro_action_three_part_split)
    (conj (@v0022_step07_causal_saddle_reduction)
    (conj (@v0022_step08_dual_hst_and_langevin_grouping)
    (conj (@v0022_step09_tilted_gaussian_and_wick_moments)
    (@v0022_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
