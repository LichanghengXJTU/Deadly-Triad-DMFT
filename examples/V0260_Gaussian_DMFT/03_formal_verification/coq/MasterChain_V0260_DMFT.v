From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0260Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0260_step01_fgf_and_rho_identity.
Check @v0260_step02_dirac_embedding_and_td_decomp.
Check @v0260_step03_multi_iteration_fourier_split.
Check @v0260_step04_gaussian_bilinear_expansion.
Check @v0260_step05_grouped_order_parameters.
Check @v0260_step06_macro_action_three_part_split.
Check @v0260_step07_causal_saddle_reduction.
Check @v0260_step08_dual_hst_and_langevin_grouping.
Check @v0260_step09_tilted_gaussian_and_wick_moments.
Check @v0260_step10_closed_macro_evolution_and_symmetry.

Theorem v0260_complete_dmft_derivation_certified :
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
         (N M B : nat) (gamma : R)
         (phi : nat -> Vec) (w w_R : Vec) (s s_next : nat)
         (eta_w eta_pi eta_f rho feta feta_next Delta R_act sigma_pi : R)
         (phi_s psi_s psi_s_next i_s kw cw c_pi c_eta : R),
    0 < INR N ->
    0 < INR M ->
    0 < INR B ->
    kw = sqrt (INR B) * cw ->
    cw = eta_w / (INR B * sqrt (INR N)) ->
    c_pi = eta_pi / (INR B * sqrt (INR M)) ->
    c_eta = eta_f / (INR B * sqrt (INR M)) ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) * (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    ((kw / sqrt (INR B)) * (rho * feta * Delta * phi_s)
     + c_pi * (force_pi sigma_pi rho Delta R_act * psi_s)
     + c_eta * (i_s + gamma * rho * feta - feta_next) * psi_s_next
     =
     (eta_w / (INR B * sqrt (INR N))) * (rho * feta * Delta * phi_s)
     + (eta_pi / (INR B * sqrt (INR M))) * (force_pi sigma_pi rho Delta R_act * psi_s)
     + (eta_f / (INR B * sqrt (INR M))) * (i_s + gamma * rho * feta - feta_next) * psi_s_next)) /\
  (forall (L N M D4 B : nat) (gamma b_mu b_aux4 cw cpi cmu c4 : R)
         (phi psi feat4 : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param4) (aux_path : nat -> AuxFieldsB)
         (F4_path fl4_path fhat4_path : nat -> nat -> R)
         (s_of s_next_of s4_of : nat -> nat -> nat),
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
      (X_path n) (Xhat_path n) (aux_path n) (F4_path n) (fhat4_path n)
      (s_of n) (s_next_of n) (s4_of n))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (Kmat : Mat) (J0 J1 J2 J3 : R),
    (forall i j : nat, Kmat i j = Kmat j i) ->
    (- (1 / 2) * sumN K_dim
         (fun k : nat => (sumN D (fun i : nat => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (- (1 / 2) *
         sumN 4%nat
           (fun i : nat =>
              sumN 4%nat
                (fun j : nat =>
                   Kmat i j * step04_scalar J0 J1 J2 J3 i * step04_scalar J0 J1 J2 J3 j))
       = (- (1 / 2) * Kmat 0%nat 0%nat * J0 * J0
          - (1 / 2) * Kmat 1%nat 1%nat * J1 * J1
          - (1 / 2) * Kmat 2%nat 2%nat * J2 * J2
          - (1 / 2) * Kmat 3%nat 3%nat * J3 * J3
          - Kmat 0%nat 1%nat * J0 * J1
          - Kmat 0%nat 2%nat * J0 * J2
          - Kmat 0%nat 3%nat * J0 * J3
          - Kmat 1%nat 2%nat * J1 * J2
          - Kmat 1%nat 3%nat * J1 * J3
          - Kmat 2%nat 3%nat * J2 * J3))) /\
  (forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3)
         (nbatch : nat) (kc_v ka_v : R)
         (Gw Gpi Feta : nat -> R)
         (eta_w eta_pi eta_f sig_pi2 rho delta R_act i_sp f_s f_sp : R),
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
    /\
    (sumN nbatch (fun b => (kc_v * Gw b + ka_v * Gpi b + Feta b) ^ 2) =
      kc_v ^ 2 * sumN nbatch (fun b => Gw b ^ 2) +
      ka_v ^ 2 * sumN nbatch (fun b => Gpi b ^ 2) +
      sumN nbatch (fun b => Feta b ^ 2) +
      2 * kc_v * ka_v * sumN nbatch (fun b => Gw b * Gpi b) +
      2 * kc_v * sumN nbatch (fun b => Gw b * Feta b) +
      2 * ka_v * sumN nbatch (fun b => Gpi b * Feta b))
    /\
    (let eps_f := (i_sp - f_sp) + gamma * rho * f_s in
     let h_w := eta_w * kc_v * rho * delta in
     let h_pi := (eta_pi / sig_pi2) * ka_v * rho * delta * R_act in
     let h_eta := eta_f * eps_f in
     h_eta ^ 2 = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2)) /\
     h_w * h_eta = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s) /\
     h_pi * h_eta = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))) /\
  (forall (N M B : nat) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : R)
  (w_R : Vec) (X Xhat : Param3)
  (yD ytau Fw Fpi Fmu : nat -> R) (OP : CollectiveOP) (L : ConjugateOP),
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
    (Phi : Mat) (cwv : Vec) (s : nat),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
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
    (inv_sN * sumN N (fun j => Phi s j * sumN N (fun k => Phi k j * cwv k)) =
      sumN N (fun k => gram_from_Phi N inv_sN Phi s k * cwv k))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    ((let detH := Hdd * Htt - Hdt ^ 2 in
      let aD := (Htt * uD - Hdt * utau) / detH in
      let atau := (- Hdt * uD + Hdd * utau) / detH in
      (- (1 / 2) *
          ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
           - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
       - (1 / 2) * (uD * aD + utau * atau)
       = - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
      (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau
       = yD * uD + ytau * utau) /\
      (- (1 / 2) * (uD * aD + utau * atau)
       = - (1 / (2 * detH)) *
           (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))
     /\
     forall (N M D4 : nat) (Xn Xnext Xhat Drift xi_step : Param4),
       dot4 N M D4 Xhat
         {| p4_w := fun j => p4_w Xnext j - p4_w Xn j;
            p4_pi := fun j => p4_pi Xnext j - p4_pi Xn j;
            p4_mu := fun j => p4_mu Xnext j - p4_mu Xn j;
            p4_aux := fun j => p4_aux Xnext j - p4_aux Xn j |}
       - dot4 N M D4 Xhat Drift - dot4 N M D4 Xhat xi_step
       = dot4 N M D4 Xhat
           {| p4_w := fun j => p4_w Xnext j - (p4_w Xn j + p4_w Drift j + p4_w xi_step j);
              p4_pi := fun j => p4_pi Xnext j - (p4_pi Xn j + p4_pi Drift j + p4_pi xi_step j);
              p4_mu := fun j => p4_mu Xnext j - (p4_mu Xn j + p4_mu Drift j + p4_mu xi_step j);
              p4_aux := fun j => p4_aux Xnext j - (p4_aux Xn j + p4_aux Drift j + p4_aux xi_step j) |})) /\
  (forall (Omega : Type) (B2 : BiStdNormal Omega)
         (sig_pi sig_mu tau xi mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    (
      - (xi ^ 2) / 2 +
        2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2)
      =
      (- ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2))) *
        (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
      (tau ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2)
    ) /\
    (
      let E := BSN_E Omega B2 in
      let Z1 := BSN_Z1 Omega B2 in
      let Z2 := BSN_Z2 Omega B2 in
      let tau0 := fun w => mtau + s_t * Z1 w in
      let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
      let v_tau := s_t ^ 2 in
      let c_Dt := a_d * s_t in
      let v_D := a_d ^ 2 + b_d ^ 2 in
      E_val Omega E Delta = mD /\
      E_val Omega E tau0 = mtau /\
      E_val Omega E (fun w => Delta w * tau0 w) = mD * mtau + c_Dt /\
      E_val Omega E (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D /\
      E_val Omega E (fun w => (Delta w) ^ 2 * tau0 w) =
        (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt /\
      E_val Omega E (fun w => (Delta w) ^ 2 * (tau0 w) ^ 2) =
        (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2
    )) /\
  (forall (d30 b30 : nat) (p30 a30 q30 : Mat) (bbar30 : Vec) (i30 k30 : nat)
         (d45 : nat) (p45 a45 sig45 : Mat) (i45 k45 : nat)
         (s34 : nat) (p0_34 p1_34 : Vec) (mu0_34 mu1_34 : nat -> Vec)
         (w0_34 w1_34 : nat -> Mat) (i34 k34 : nat)
         (b37 : nat) (c_start37 : Vec) (h_step37 : nat -> Vec) (i37 j37 : nat)
         (s32 n32 : nat) (inv_n32 : R) (phi32 m1_32 m2_32 : Mat),
  (0 < b30)%nat ->
  (i30 < d30)%nat ->
  (k30 < d30)%nat ->
  (forall r s, (r < d30)%nat -> (s < d30)%nat -> p30 r s = p30 s r) ->
  (i45 < d45)%nat ->
  (k45 < d45)%nat ->
  (forall r s, (r < d45)%nat -> (s < d45)%nat -> p45 r s = p45 s r) ->
  (forall r s, (r < d45)%nat -> (s < d45)%nat -> sig45 r s = sig45 s r) ->
  sumN s34 (fun s => p0_34 s + p1_34 s) = 1 ->
  (let b_r := INR b30 in
   let r_mat := mat_mul d30 p30 (mat_trans a30) in
   let apa := mat_mul d30 (mat_mul d30 a30 p30) (mat_trans a30) in
   let bbt := mat_outer bbar30 bbar30 in
   let i_p_a := mat_add mat_id a30 in
   let d_eff := fun r s => (1 / b_r) * (q30 r s - bbt r s - apa r s) in
   (p30 i30 k30 + r_mat i30 k30 + mat_trans r_mat i30 k30 +
      (1 / b_r) * (q30 i30 k30 - bbt i30 k30) +
      ((b_r - 1) / b_r) * apa i30 k30 =
    mat_mul d30 (mat_mul d30 i_p_a p30) (mat_trans i_p_a) i30 k30 +
      d_eff i30 k30)
   /\
   (b30 = 1%nat ->
    mat_mul d30 (mat_mul d30 i_p_a p30) (mat_trans i_p_a) i30 k30 +
      d_eff i30 k30 =
    p30 i30 k30 + mat_mul d30 p30 (mat_trans a30) i30 k30 +
      mat_mul d30 a30 p30 i30 k30 + q30 i30 k30 - bbt i30 k30))
  /\
  (
   (let p_next :=
      mat_add (mat_mul d45 (mat_mul d45 a45 p45) (mat_trans a45)) sig45 in
    mat_trans p_next i45 k45 = p_next i45 k45)
   /\
   (
    (let cbar :=
       fun r => sumN s34 (fun s => p0_34 s * mu0_34 s r + p1_34 s * mu1_34 s r) in
     sumN s34 (fun s =>
       p0_34 s * (w0_34 s i34 k34 + mu0_34 s i34 * mu0_34 s k34) +
       p1_34 s * (w1_34 s i34 k34 + mu1_34 s i34 * mu1_34 s k34)) -
       cbar i34 * cbar k34 =
     sumN s34 (fun s =>
       p0_34 s * (w0_34 s i34 k34 +
         (mu0_34 s i34 - cbar i34) * (mu0_34 s k34 - cbar k34)) +
       p1_34 s * (w1_34 s i34 k34 +
         (mu1_34 s i34 - cbar i34) * (mu1_34 s k34 - cbar k34))))
    /\
    (
     (let c_acc := acc_prefix b37 h_step37 in
      (c_start37 i37 + c_acc i37) * (c_start37 j37 + c_acc j37) =
      c_start37 i37 * c_start37 j37 + c_start37 i37 * c_acc j37 +
        c_acc i37 * c_start37 j37 +
        sumN b37 (fun k =>
          acc_prefix k h_step37 i37 * h_step37 k j37 +
          h_step37 k i37 * acc_prefix k h_step37 j37 +
          h_step37 k i37 * h_step37 k j37))
     /\
     (let p1_span := span_cov s32 n32 inv_n32 phi32 m1_32 in
      let p2_span := span_cov s32 n32 inv_n32 phi32 m2_32 in
      let k_gram := gram_from_Phi n32 inv_n32 phi32 in
      frob_inner n32 p1_span p2_span =
      sumN s32 (fun s1 =>
        sumN s32 (fun s2 =>
          sumN s32 (fun t1 =>
            sumN s32 (fun t2 =>
              k_gram s1 t1 * m1_32 s1 s2 * k_gram s2 t2 * m2_32 t1 t2)
          )
        )
      )
     )
    )
   )
  )).
Proof.
  exact (conj (@v0260_step01_fgf_and_rho_identity)
    (conj (@v0260_step02_dirac_embedding_and_td_decomp)
    (conj (@v0260_step03_multi_iteration_fourier_split)
    (conj (@v0260_step04_gaussian_bilinear_expansion)
    (conj (@v0260_step05_grouped_order_parameters)
    (conj (@v0260_step06_macro_action_three_part_split)
    (conj (@v0260_step07_causal_saddle_reduction)
    (conj (@v0260_step08_dual_hst_and_langevin_grouping)
    (conj (@v0260_step09_tilted_gaussian_and_wick_moments)
    (@v0260_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
