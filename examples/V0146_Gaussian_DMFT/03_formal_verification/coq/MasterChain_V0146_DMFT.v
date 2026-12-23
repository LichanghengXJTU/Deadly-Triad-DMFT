From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0146Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0146_step01_fgf_and_rho_identity.
Check @v0146_step02_dirac_embedding_and_td_decomp.
Check @v0146_step03_multi_iteration_fourier_split.
Check @v0146_step04_gaussian_bilinear_expansion.
Check @v0146_step05_grouped_order_parameters.
Check @v0146_step06_macro_action_three_part_split.
Check @v0146_step07_causal_saddle_reduction.
Check @v0146_step08_dual_hst_and_langevin_grouping.
Check @v0146_step09_tilted_gaussian_and_wick_moments.
Check @v0146_step10_closed_macro_evolution_and_symmetry.

Theorem v0146_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega) L N M D4
         (X_traj : Omega -> nat -> Param4)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0 /\
     rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi)
       = rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
     sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp))
       = sumN S_cnt p_cur)) /\
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
    (N M : nat) (gamma : R) (phi psi : nat -> Vec) (psi_next : Vec)
    (w w_R : Vec) (s s_next : nat) (P : Param4) (q : Vec)
    (Bbatch etaw etapi etaf eta_mu kc ka isrc rho Delta R_act sigpi2 feta_next : R),
    0 < INR N ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (dot N (fun j =>
       Step02_Fw N etaw Bbatch kc rho Delta phi s j +
       Step02_Fpi M etapi Bbatch ka rho Delta R_act sigpi2 psi s j +
       Step02_Feta M etaf Bbatch gamma rho kc isrc feta_next psi_next j +
       Step02_Fmu eta_mu P j) q =
     dot N (Step02_Fw N etaw Bbatch kc rho Delta phi s) q +
     dot N (Step02_Fpi M etapi Bbatch ka rho Delta R_act sigpi2 psi s) q +
     dot N (Step02_Feta M etaf Bbatch gamma rho kc isrc feta_next psi_next) q +
     dot N (Step02_Fmu eta_mu P) q)) /\
  (forall (L N M D4 B : nat) (gamma b_mu b_aux4 cw cpi cmu c4 : R)
         (phi psi feat4 : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param4) (aux_path : nat -> AuxFieldsB)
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
        (X_path n) (Xhat_path n) (aux_path n)
        (F4_path n) (fhat4_path n)
        (s_of n) (s_next_of n) (s4_of n))) /\
  ((forall D K_dim L_mat q,
     - (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2) =
     - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
  /\
  (forall N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat,
     (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
     (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
     S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
     S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (Gw Gp Gm kc ka : nat -> R)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : R),
    sig_pi2 <> 0 ->
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
       (- (1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X) -
        yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) -
        (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X))
       + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) -
          (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) -
          (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) -
          (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) -
          (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) -
          (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
       + (- (1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) -
          (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) -
          (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) -
          cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) -
          cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) -
          cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))
    /\
    (sumN B (fun b => (kc b * Gw b + ka b * Gp b + Gm b) ^ 2) =
       sumN B (fun b =>
         (kc b) ^ 2 * (Gw b) ^ 2 +
         (ka b) ^ 2 * (Gp b) ^ 2 +
         (Gm b) ^ 2 +
         2 * (kc b * ka b) * (Gw b * Gp b) +
         2 * (kc b) * (Gw b * Gm b) +
         2 * (ka b) * (Gp b * Gm b)))
    /\
    let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
    let h_w := eta_w * kc_v * rho * delta in
    let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
    let h_eta := eta_f * eps_f in
    (h_eta ^ 2 =
       (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 +
         2 * gamma * rho * f_s * (i_sp - f_sp) +
         (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2)) /\
     h_w * h_eta =
       (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) +
         gamma * kc_v * (rho ^ 2) * delta * f_s) /\
     h_pi * h_eta =
       (eta_pi * eta_f / sig_pi2) *
         (ka_v * rho * delta * R_act * (i_sp - f_sp) +
          gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))) /\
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
    S_GA_expanded_RHS N M KB cw
      (Fw b) (yD b) inv_sN gamma
      cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N M Sdim : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (cwS cpiS cmuS cetaS : Vec),
  S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt)
    = - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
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
  (forall s, (s < Sdim)%nat ->
     inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cwS t)))
     = sumN Sdim (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cwS t)) /\
  (forall s, (s < Sdim)%nat ->
     inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cpiS t)))
     = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cpiS t)) /\
  (forall s, (s < Sdim)%nat ->
     inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cmuS t)))
     = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cmuS t)) /\
  (forall s, (s < Sdim)%nat ->
     inv_sM * sumN M (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cetaS t)))
     = sumN Sdim (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cetaS t))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (N M D4 : nat) (Xn Xnext Xhat Drift xi_step : Param4),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ((let aD := (Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2) in
      let atau := (- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2) in
      ((- (1 / 2) *
          ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
           (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2)) -
        (1 / 2) * (uD * aD + utau * atau) =
        - (1 / 2) *
          (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
       (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) /\
       (- (1 / 2) * (uD * aD + utau * atau) =
        - (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))) /\
     (dot4 N M D4 Xhat
        {| p4_w := fun j => p4_w Xnext j - p4_w Xn j;
           p4_pi := fun j => p4_pi Xnext j - p4_pi Xn j;
           p4_mu := fun j => p4_mu Xnext j - p4_mu Xn j;
           p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |} -
      dot4 N M D4 Xhat Drift -
      dot4 N M D4 Xhat xi_step =
      dot4 N M D4 Xhat
        {| p4_w := fun j =>
             p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
           p4_pi := fun j =>
             p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
           p4_mu := fun j =>
             p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
           p4_aux := fun j =>
             p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |}))) /\
  (forall (sig_pi sig_mu tau xi : R)
         (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    ( - (xi ^ 2) / 2
      + 2 * ( - ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2)
      = - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))
            * (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2
          + (tau ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2) )
    /\
    ( E_val Omega (BSN_E Omega B2)
        (fun w =>
          ((mD + a_d * BSN_Z1 Omega B2 w + b_d * BSN_Z2 Omega B2 w) ^ 2)
          * ((mtau + s_t * BSN_Z1 Omega B2 w) ^ 2))
      = (mD ^ 2 + (a_d ^ 2 + b_d ^ 2)) * (mtau ^ 2 + s_t ^ 2)
        + 4 * mD * mtau * (a_d * s_t)
        + 2 * (a_d * s_t) ^ 2)) /\
  (forall
    (D B : nat) (P A Q1 : Mat) (bbar : Vec) (i30 k30 : nat)
    (HB : (0 < B)%nat)
    (Hi30 : (i30 < D)%nat)
    (Hk30 : (k30 < D)%nat)
    (HP : forall (r s : nat), (r < D)%nat -> (s < D)%nat -> P r s = P s r)
    (D45 : nat) (P45 A_dyn Sigma_step : Mat) (i45 k45 : nat)
    (Hi45 : (i45 < D45)%nat)
    (Hk45 : (k45 < D45)%nat)
    (HP45 : forall (r s : nat), (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r)
    (HSig45 : forall (r s : nat), (r < D45)%nat -> (s < D45)%nat -> Sigma_step r s = Sigma_step s r)
    (S_gram N_gram : nat) (inv_N : R) (Phi M1 M2 : Mat)
    (S_cov : nat) (p0 p1 : Vec) (mu0 mu1 : nat -> Vec) (W0 W1 : nat -> Mat)
    (i34 k34 : nat)
    (Hsum : sumN S_cov (fun s => p0 s + p1 s) = 1)
    (B_acc : nat) (c_start : Vec) (h_step : nat -> Vec) (i37 j37 : nat),
  (let B_r := INR B in
   let R_mat := mat_mul D P (mat_trans A) in
   let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
   let bbT := mat_outer bbar bbar in
   let I_p_A := mat_add mat_id A in
   let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
   P i30 k30 + R_mat i30 k30 + mat_trans R_mat i30 k30 +
     (1 / B_r) * (Q1 i30 k30 - bbT i30 k30) +
     ((B_r - 1) / B_r) * APA i30 k30 =
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i30 k30 + D_eff i30 k30) /\
  (let B_r := INR B in
   let R_mat := mat_mul D P (mat_trans A) in
   let APA := mat_mul D (mat_mul D A P) (mat_trans A) in
   let bbT := mat_outer bbar bbar in
   let I_p_A := mat_add mat_id A in
   let D_eff := fun r s => (1 / B_r) * (Q1 r s - bbT r s - APA r s) in
   B = 1%nat ->
   mat_mul D (mat_mul D I_p_A P) (mat_trans I_p_A) i30 k30 + D_eff i30 k30 =
   P i30 k30 + mat_mul D P (mat_trans A) i30 k30 +
     mat_mul D A P i30 k30 + Q1 i30 k30 - bbT i30 k30) /\
  (let P_next45 :=
     mat_add (mat_mul D45 (mat_mul D45 A_dyn P45) (mat_trans A_dyn)) Sigma_step
   in mat_trans P_next45 i45 k45 = P_next45 i45 k45) /\
  (let cbar := fun r => sumN S_cov (fun s => p0 s * mu0 s r + p1 s * mu1 s r) in
   sumN S_cov (fun s => p0 s * (W0 s i34 k34 + mu0 s i34 * mu0 s k34) +
     p1 s * (W1 s i34 k34 + mu1 s i34 * mu1 s k34)) - cbar i34 * cbar k34 =
   sumN S_cov (fun s => p0 s * (W0 s i34 k34 + (mu0 s i34 - cbar i34) * (mu0 s k34 - cbar k34)) +
     p1 s * (W1 s i34 k34 + (mu1 s i34 - cbar i34) * (mu1 s k34 - cbar k34)))) /\
  (let C_B := acc_prefix B_acc h_step in
   (c_start i37 + C_B i37) * (c_start j37 + C_B j37) =
   c_start i37 * c_start j37 + c_start i37 * C_B j37 + C_B i37 * c_start j37 +
   sumN B_acc (fun kk => acc_prefix kk h_step i37 * h_step kk j37 +
     h_step kk i37 * acc_prefix kk h_step j37 + h_step kk i37 * h_step kk j37)) /\
  (let P1 := span_cov S_gram N_gram inv_N Phi M1 in
   let P2 := span_cov S_gram N_gram inv_N Phi M2 in
   let K := gram_from_Phi N_gram inv_N Phi in
   frob_inner N_gram P1 P2 =
   sumN S_gram (fun s1 => sumN S_gram (fun s2 => sumN S_gram (fun t1 =>
     sumN S_gram (fun t2 => K s1 t1 * M1 s1 s2 * K s2 t2 * M2 t1 t2)))))).
Proof.
  exact (conj (@v0146_step01_fgf_and_rho_identity)
    (conj (@v0146_step02_dirac_embedding_and_td_decomp)
    (conj (@v0146_step03_multi_iteration_fourier_split)
    (conj (@v0146_step04_gaussian_bilinear_expansion)
    (conj (@v0146_step05_grouped_order_parameters)
    (conj (@v0146_step06_macro_action_three_part_split)
    (conj (@v0146_step07_causal_saddle_reduction)
    (conj (@v0146_step08_dual_hst_and_langevin_grouping)
    (conj (@v0146_step09_tilted_gaussian_and_wick_moments)
    (@v0146_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
