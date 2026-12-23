From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0224Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0224_step01_fgf_and_rho_identity.
Check @v0224_step02_dirac_embedding_and_td_decomp.
Check @v0224_step03_multi_iteration_fourier_split.
Check @v0224_step04_gaussian_bilinear_expansion.
Check @v0224_step05_grouped_order_parameters.
Check @v0224_step06_macro_action_three_part_split.
Check @v0224_step07_causal_saddle_reduction.
Check @v0224_step08_dual_hst_and_langevin_grouping.
Check @v0224_step09_tilted_gaussian_and_wick_moments.
Check @v0224_step10_closed_macro_evolution_and_symmetry.

Theorem v0224_complete_dmft_derivation_certified :
  (forall (Omega : Type) (E : NormExpectation Omega)
         (L N M D4 : nat) (X_traj : Omega -> nat -> Param4)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0) /\
    (rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
       = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi) /\
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
       = sumN S_cnt p_cur)) /\
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M B : nat) (gamma etaw etapi etaf sig_pi kc rho Delta ip R_act : R)
         (phi psi : nat -> Vec) (s s_next : nat) (p : Param4) (w_R : Vec),
    (0 < INR N) ->
    (0 < INR M) ->
    (0 < INR B) ->
    (sig_pi <> 0) ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1))
    /\
    (proj_V N phi w_R s + gamma * proj_V N phi (p4_w p) s_next -
       proj_V N phi (p4_w p) s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - p4_w p j) (phi s) +
        gamma * dot N (p4_w p) (phi s_next)))
    /\
    (((etaw / (INR B * sqrt (INR N))) *
        (kc * rho * Delta * proj_V N phi (p4_w p) s) +
      (etapi / (INR B * sqrt (INR M))) *
        ((1 + proj_V M psi (p4_aux p) s) *
           force_pi sig_pi rho Delta R_act) +
      (etaf / (INR B * sqrt (INR M))) *
        ((ip + gamma * rho * (1 + proj_V M psi (p4_aux p) s) -
           (1 + proj_V M psi (p4_aux p) s_next)) *
          proj_V M psi (p4_aux p) s_next))
     =
     ((sqrt (INR B) * (etaw / (INR B * sqrt (INR N)))) *
        kc * rho * Delta * proj_V N phi (p4_w p) s / sqrt (INR B) +
      etapi * (1 + proj_V M psi (p4_aux p) s) * rho * Delta * R_act /
        (INR B * sqrt (INR M) * sig_pi ^ 2) +
      etaf * (ip + gamma * rho * (1 + proj_V M psi (p4_aux p) s) -
        (1 + proj_V M psi (p4_aux p) s_next)) *
        proj_V M psi (p4_aux p) s_next /
        (INR B * sqrt (INR M))))) /\
  (forall (L N M D4 B : nat) (gamma b_mu b_aux4 cw cpi cmu c4 : R)
         (phi psi feat4 : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param4)
         (aux_path : nat -> AuxFieldsB)
         (F4_path fl4_path fhat4_path : nat -> nat -> R)
         (s_of s_next_of s4_of : nat -> nat -> nat),
    sumN L (fun n =>
      S_fourier_4sec_step_LHS N M D4 B gamma b_mu b_aux4 cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)
        (F4_path n) (fl4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n)) =
    sumN L (fun n =>
      S_kin_4sec_step N M D4 B b_mu b_aux4
        (X_path n) (X_path (S n)) (Xhat_path n) (J_path n) (aux_path n)
        (fl4_path n) (fhat4_path n)) +
    sumN L (fun n =>
      S_feature_4sec_step N M D4 B gamma cw cpi cmu c4
        (phi n) (psi n) (feat4 n) w_R
        (X_path n) (Xhat_path n) (aux_path n) (F4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N : nat) (K : Mat) (J : Vec),
    - (1 / 2) *
        sumN K_dim
          (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
      = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q
    /\
    - (1 / 2) *
        dot N J (fun i => sumN N (fun j => K i j * J j))
      = - (1 / 2) *
        sumN N (fun i => sumN N (fun j => K i j * J i * J j))) /\
  (forall (N M B : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (kc ka : R) (Gw Gpi : nat -> R)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : R),
    sig_pi2 <> 0 ->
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
       - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\ (sumN B (fun b => (kc * Gw b + ka * Gpi b) ^ 2) =
        kc ^ 2 * sumN B (fun b => Gw b ^ 2)
        + 2 * kc * ka * sumN B (fun b => Gw b * Gpi b)
        + ka ^ 2 * sumN B (fun b => Gpi b ^ 2))
    /\ (let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
        let h_w := eta_w * kc_v * rho * delta in
        let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
        let h_eta := eta_f * eps_f in
        (h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2)))
        /\ (h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s))
        /\ (h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s)))) /\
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
  S_collective_pair B_r OP L + S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
  sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
  sumN B (fun b => S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (s : nat),
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0
    /\
    inv_sN * sumN N (fun j =>
      Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c t)))
    =
    sumN Sdim (fun t =>
      gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t)) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (N M D4 : nat)
         (Xn Xnext Xhat Drift xi_step : Param4),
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
  (forall (sig_pi sig_mu tau0 xi : R)
         (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    ((- (xi ^ 2) / 2 +
        2 * (- ((tau0 + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2)
      )
      = - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau0) ^ 2 +
        (tau0 ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2)
    )
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) = mD)
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => mtau + s_t * BSN_Z1 Omega B2 w) = mtau)
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) *
                 (mtau + s_t * BSN_Z1 Omega B2 w)) =
       mD * mtau + a_d * s_t)
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2) =
       mD ^ 2 + (a_d ^ 2 + b_d ^ 2))
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2 *
                 (mtau + s_t * BSN_Z1 Omega B2 w)) =
       (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * mtau + 2 * mD * (a_d * s_t))
    /\
    (E_val Omega (BSN_E Omega B2)
       (fun w => (mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2 *
                 (mtau + s_t * BSN_Z1 Omega B2 w) ^ 2) =
       (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2) +
       4 * mD * mtau * (a_d * s_t) + 2 * ((a_d * s_t) ^ 2))) /\
  (forall
    (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i k : nat)
    (D45 : nat) (P45 A_dyn Sigma_step : Mat) (i45 k45 : nat)
    (S_cnt N : nat) (inv_N : R) (Phi M1 M2 : Mat)
    (S34 : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec)
    (W0 W1 : nat -> Mat) (i34 k34 : nat)
    (B37 : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat),
  (0 < B)%nat ->
  (i < D)%nat ->
  (k < D)%nat ->
  (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
  (i45 < D45)%nat ->
  (k45 < D45)%nat ->
  (forall r s, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
  (forall r s, (r < D45)%nat -> (s < D45)%nat -> Sigma_step r s = Sigma_step s r) ->
  sumN S34 (fun s => p0 s + p1 s) = 1 ->
  step10_eq30_first D B P A Q1 bbar i k /\
  (B = 1%nat -> step10_eq30_second D B P A Q1 bbar i k) /\
  step10_eq45 D45 P45 A_dyn Sigma_step i45 k45 /\
  step10_eq34 S34 p0 p1 mu0 mu1 W0 W1 i34 k34 /\
  step10_eq37 B37 c_start h_step i37 j37 /\
  step10_eq32 S_cnt N inv_N Phi M1 M2).
Proof.
  exact (conj (@v0224_step01_fgf_and_rho_identity)
    (conj (@v0224_step02_dirac_embedding_and_td_decomp)
    (conj (@v0224_step03_multi_iteration_fourier_split)
    (conj (@v0224_step04_gaussian_bilinear_expansion)
    (conj (@v0224_step05_grouped_order_parameters)
    (conj (@v0224_step06_macro_action_three_part_split)
    (conj (@v0224_step07_causal_saddle_reduction)
    (conj (@v0224_step08_dual_hst_and_langevin_grouping)
    (conj (@v0224_step09_tilted_gaussian_and_wick_moments)
    (@v0224_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
