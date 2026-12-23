From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0191Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0191_ngq_step01_markov_trace_fgf.
Check @v0191_ngq_step02_dirac_and_kesten_step.
Check @v0191_ngq_step03_fourier_trace_split.
Check @v0191_ngq_step04_trace_36_term_expansion.
Check @v0191_ngq_step05_trace_Q_parameters.
Check @v0191_ngq_step06_weighted_macro_split.
Check @v0191_ngq_step07_kernel_span_projection.
Check @v0191_ngq_step08_functional_measure_pushforward.
Check @v0191_ngq_step09_compact_measure_pole_elimination.
Check @v0191_ngq_step10_frechet_covariance_evolution.
Check @v0191_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0191_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
         (X_traj : Omega -> nat -> Param3)
         (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    (sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur)
    /\ (FGF_Z E L N M X_traj zero_sources = mkC 1 0)) /\
  (forall (x0 i_t gamma rho F c_i c_j u_i u_j v_i v_j tau sigpi Ftre fstar Delta Ract : R),
    0 < sigpi ->
    (step02_dirac_eval (fun z : R => (z + i_t) * (z + gamma * rho * F)) x0
       = x0 ^ 2 + x0 * (i_t + gamma * rho * F) + i_t * gamma * rho * F) /\
    ((let F_next := i_t + gamma * rho * F in
      let c_next_i := c_i + u_i + v_i * F in
      let c_next_j := c_j + u_j + v_j * F in
      (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2)) /\
      (c_next_i * F_next =
         (c_i + u_i) * i_t +
         ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
         (v_i * gamma * rho) * (F ^ 2)) /\
      (c_next_i * c_next_j =
         (c_i + u_i) * (c_j + u_j) +
         ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
         (v_i * v_j) * (F ^ 2)) /\
      (let g_canon := 199 / 200 in
       let sp_canon := 4 / 5 in
       let h_canon := 34 / 25 in
       let base_l2 := (g_canon ^ 2) / (sp_canon * sqrt h_canon) in
       1 < base_l2 /\ 1 < base_l2 * exp ((tau ^ 2) / h_canon))) /\
    (let Gw := rho * Delta in
     let Gpi := rho * Delta * Ract / sigpi ^ 2 in
     let Fw := Ftre * Gw in
     let Fpi := fstar * Gpi in
     sigpi ^ 2 * Fw * Fpi = Ftre * fstar * rho ^ 2 * Delta ^ 2 * Ract))) /\
  (forall (N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> nat -> Vec) (w_R : Vec)
         (X0 X1 Xhat Jp : Param3) (aux : AuxFieldsB)
         (s0 s1 : nat -> nat),
    sumN (1%nat) (fun _ : nat =>
      S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
        (phi 0%nat) (psi 0%nat) w_R X0 X1 Xhat Jp aux s0 s1) =
    sumN (1%nat) (fun _ : nat =>
      S_kin_src_aux_step N M B b_mu X0 X1 Xhat Jp aux) +
    sumN (1%nat) (fun _ : nat =>
      S_feature_linear_step N M B gamma cw cpi cmu
        (phi 0%nat) (psi 0%nat) w_R X0 Xhat aux s0 s1)) /\
  (forall (N M : nat) (KB : KernelBlocks)
         (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
         (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat ->
                 mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat ->
                 mat_ss KB i j = mat_ss KB j i) ->
    S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (forall (Nbatch : nat) (B_r eta_w eta_pi sig_pi2 : R)
         (ftr fstar rho delta ract : nat -> R),
    0 < B_r -> 0 < sig_pi2 ->
    (sumN Nbatch
      (fun b =>
        (((eta_w / B_r) * ftr b * rho b * delta b) ^ 2))
     = (eta_w ^ 2 / B_r ^ 2) *
       sumN Nbatch
         (fun b => (ftr b) ^ 2 * (rho b) ^ 2 * (delta b) ^ 2))
    /\ (sumN Nbatch
          (fun b =>
            (((eta_w / B_r) * ftr b * rho b * delta b) *
             ((((eta_pi / B_r) * fstar b * rho b * delta b * ract b) / sig_pi2))))
        = (eta_w * eta_pi / B_r ^ 2) *
          sumN Nbatch
            (fun b =>
              ftr b * fstar b * (rho b) ^ 2 * (delta b) ^ 2 * ract b / sig_pi2))
    /\ (sumN Nbatch
          (fun b =>
            ((((eta_pi / B_r) * fstar b * rho b * delta b * ract b) / sig_pi2) ^ 2))
        = (eta_pi ^ 2 / B_r ^ 2) *
          sumN Nbatch
            (fun b =>
              (fstar b) ^ 2 * (rho b) ^ 2 * (delta b) ^ 2 * (ract b) ^ 2 / sig_pi2 ^ 2))) /\
  (forall (N M B : nat) (KB : KernelBlocks)
         (inv_sN inv_sM gamma kw kpi kmu : R)
         (w_R : Vec) (X Xhat : Param3)
         (yD ytau Fw Fpi Fmu : nat -> R)
         (OP : CollectiveOP) (L : ConjugateOP),
    (0 < B)%nat ->
    H_DD OP = h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X) ->
    H_Dtau OP = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
                       (p_w X) (p_pi X) (p_mu X) ->
    H_tautau OP = h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X) ->
    U_wD OP = r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
    U_wtau OP = r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
    U_piD OP = r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
    U_pitau OP = r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
    U_muD OP = r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
    U_mutau OP = r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
    (INR B) * Q_ww OP = sumN B (fun b => Fw b * Fw b) ->
    (INR B) * Q_pipi OP = sumN B (fun b => Fpi b * Fpi b) ->
    (INR B) * Q_mumu OP = sumN B (fun b => Fmu b * Fmu b) ->
    (INR B) * Q_wpi OP = sumN B (fun b => Fw b * Fpi b) ->
    (INR B) * Q_wmu OP = sumN B (fun b => Fw b * Fmu b) ->
    (INR B) * Q_pimu OP = sumN B (fun b => Fpi b * Fmu b) ->
    S_collective_pair (INR B) OP L +
    S_AC_exponent N M KB (INR B) inv_sN inv_sM gamma kw kpi kmu
                  w_R X Xhat OP L +
    sumN B
      (fun b =>
         S_traj_single_exponent
           (kw / sqrt (INR B))
           (kpi / sqrt (INR B))
           (kmu / sqrt (INR B))
           (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B
      (fun b =>
         S_GA_expanded_RHS N M KB
           (kw / sqrt (INR B)) (Fw b) (yD b) inv_sN gamma
           (kpi / sqrt (INR B)) (Fpi b)
           (kmu / sqrt (INR B)) (Fmu b) (ytau b) inv_sM
           w_R X Xhat)) /\
  (forall (N S_cnt : nat) (inv_sN : R) (Phi : Mat) (c_w : Vec) (i : nat),
    sumN S_cnt (fun j : nat => gram_from_Phi N (inv_sN * inv_sN) Phi i j * c_w j)
    =
    sumN N (fun s : nat =>
      (inv_sN * Phi i s) *
      sumN S_cnt (fun j : nat => (inv_sN * Phi j s) * c_w j))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R)
         (z_next : nat -> Vec) (i k : nat),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
    (let detH := Hdd * Htt - Hdt ^ 2 in
     let aD := (Htt * uD - Hdt * utau) / detH in
     let atau := (- Hdt * uD + Hdd * utau) / detH in
     (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
                     (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2)) -
        (1 / 2) * (uD * aD + utau * atau) =
      - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
     (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
      yD * uD + ytau * utau) /\
     (- (1 / 2) * (uD * aD + utau * atau) =
      - (1 / (2 * detH)) *
        (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))
    /\
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
       sumN Q (fun q => wq q * z_next q i) /\
     sumN S_cnt
       (fun s => sumN Q
         (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
       sumN Q (fun q => wq q * (z_next q i * z_next q k)))) /\
  (forall (Q : nat) (wq tau_q : nat -> R) (xi B tau : R),
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> Rabs (tau_q q) <= B) ->
    0 <= B ->
    ((1 / 2) * xi ^ 2 - (25 / 32) * (xi + tau) ^ 2 =
       - ((9 / 32) * (xi + (25 / 9) * tau) ^ 2) +
         (25 / 18) * tau ^ 2) /\
    (Step09_log_rho tau xi =
       ln (5 / 4) - (9 / 32) * (xi + (25 / 9) * tau) ^ 2 +
         (25 / 18) * tau ^ 2) /\
    (Rabs tau <= B ->
       Step09_log_rho tau xi <= ln (5 / 4) + (25 / 18) * B ^ 2) /\
    (Rabs tau <= B ->
       Step09_rho tau xi <= (5 / 4) * exp ((25 / 18) * B ^ 2)) /\
    (sumN Q (fun q : nat => wq q * Step09_rho (tau_q q) xi) <=
       (5 / 4) * exp ((25 / 18) * B ^ 2))) /\
  (forall (Q : nat) (wq : Vec) (z dz : nat -> Vec) (i k : nat),
    let z_bar := fun r => sumN Q (fun q => wq q * z q r) in
    let dz_bar := fun r => sumN Q (fun q => wq q * dz q r) in
    let Sig_zz := fun r s =>
      sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
    let C_ng := fun r s =>
      sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
    let Sig_dd := fun r s =>
      sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
    let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
    (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) /\
    (sumN Q (fun q =>
       wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) *
              ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) /\
    (M_next k i = M_next i k)) /\
  (forall (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec)
         (F_star c_star inv_N : R)
         (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat ->
    let omega_raw :=
      fun q : nat => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
    let Z_norm := sumN Q omega_raw in
    let w_R_q := fun q : nat => omega_raw q / Z_norm in
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
    let K_L := gram_from_Phi N inv_N Phi in
    let K_R := gram_from_Phi N inv_N Psi in
    (forall q : nat, 0 < omega_raw q /\ omega_raw q <= 1) /\
    (0 < Z_norm /\ sumN Q w_R_q = 1) /\
    (0 < 1 - sumN Q (fun q : nat => (w_R_q q) ^ 2)) /\
    (frob_inner N P1 P2 =
      sumN S_cnt (fun s1 =>
        sumN S_cnt (fun s2 =>
          sumN S_cnt (fun t1 =>
            sumN S_cnt (fun t2 =>
              K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))).
Proof.
  exact (conj (@v0191_ngq_step01_markov_trace_fgf)
    (conj (@v0191_ngq_step02_dirac_and_kesten_step)
    (conj (@v0191_ngq_step03_fourier_trace_split)
    (conj (@v0191_ngq_step04_trace_36_term_expansion)
    (conj (@v0191_ngq_step05_trace_Q_parameters)
    (conj (@v0191_ngq_step06_weighted_macro_split)
    (conj (@v0191_ngq_step07_kernel_span_projection)
    (conj (@v0191_ngq_step08_functional_measure_pushforward)
    (conj (@v0191_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0191_ngq_step10_frechet_covariance_evolution)
    (@v0191_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
