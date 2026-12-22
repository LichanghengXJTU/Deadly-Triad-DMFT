From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0036Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0036_ngq_step01_markov_trace_fgf.
Check @v0036_ngq_step02_dirac_and_kesten_step.
Check @v0036_ngq_step03_fourier_trace_split.
Check @v0036_ngq_step04_trace_36_term_expansion.
Check @v0036_ngq_step05_trace_Q_parameters.
Check @v0036_ngq_step06_weighted_macro_split.
Check @v0036_ngq_step07_kernel_span_projection.
Check @v0036_ngq_step08_functional_measure_pushforward.
Check @v0036_ngq_step09_compact_measure_pole_elimination.
Check @v0036_ngq_step10_frechet_covariance_evolution.
Check @v0036_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0036_complete_dmft_derivation_certified :
  (forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R)
         (Omega : Type) (E : NormExpectation Omega)
         (L N M D4 : nat) (X_traj : Omega -> nat -> Param4),
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur /\
    FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0) /\
  (forall (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau target value : R),
    step02_dirac_eval (value - target) target = value /\
    (let F_next := i_t + gamma * rho * F in
     let c_next_i := c_i + u_i + v_i * F in
     let c_next_j := c_j + u_j + v_j * F in
     (F_next ^ 2 = i_t ^ 2 + 2 * gamma * i_t * rho * F + (gamma ^ 2) * (rho ^ 2) * (F ^ 2)) /\
     (c_next_i * F_next = (c_i + u_i) * i_t + ((c_i + u_i) * gamma * rho + v_i * i_t) * F + (v_i * gamma * rho) * (F ^ 2)) /\
     (c_next_i * c_next_j = (c_i + u_i) * (c_j + u_j) + ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F + (v_i * v_j) * (F ^ 2)) /\
     (let g_canon := 199 / 200 in
      let sp_canon := 4 / 5 in
      let h_canon := 34 / 25 in
      let base_l2 := (g_canon ^ 2) / (sp_canon * sqrt h_canon) in
      1 < base_l2 /\ 1 < base_l2 * exp ((tau ^ 2) / h_canon)))) /\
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
  (forall (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
  (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
  S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (forall (B : nat) (Fw Fpi Feta : nat -> R),
    INR B <> 0 ->
    step05_Q B Fw Fw + step05_Q B Fpi Fpi + step05_Q B Feta Feta
    + 2 * step05_Q B Fw Fpi + 2 * step05_Q B Fw Feta
    + 2 * step05_Q B Fpi Feta
    = step05_Q B (fun b => Fw b + Fpi b + Feta b)
                 (fun b => Fw b + Fpi b + Feta b)) /\
  (forall (N M B : nat)
         (KB : KernelBlocks)
         (inv_sN inv_sM gamma kw kpi kmu : R)
         (w_R : Vec) (X Xhat : Param3)
         (yD ytau Fw Fpi Fmu : nat -> R)
         (OP : CollectiveOP) (L : ConjugateOP)
         (Hvec Uvec : Vec) (Qmat : Mat)
         (LamH LamU : R),
    (0 < B)%nat ->
    H_DD OP = h_DD N KB (inv_sN ^ 2) gamma w_R (p_w X) ->
    H_Dtau OP = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
    H_tautau OP = h_tautau M KB (inv_sM ^ 2) (p_pi X) (p_mu X) ->
    U_wD OP = r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
    U_wtau OP = r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
    U_piD OP = r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
    U_pitau OP = r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
    U_muD OP = r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
    U_mutau OP = r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
    INR B * Q_ww OP = sumN B (fun b : nat => Fw b * Fw b) ->
    INR B * Q_pipi OP = sumN B (fun b : nat => Fpi b * Fpi b) ->
    INR B * Q_mumu OP = sumN B (fun b : nat => Fmu b * Fmu b) ->
    INR B * Q_wpi OP = sumN B (fun b : nat => Fw b * Fpi b) ->
    INR B * Q_wmu OP = sumN B (fun b : nat => Fw b * Fmu b) ->
    INR B * Q_pimu OP = sumN B (fun b : nat => Fpi b * Fmu b) ->
    Step06_Spair (INR B) LamH LamU (Step06_Qtot Qmat) +
    Step06_SAC (Step06_Htot Hvec) (Step06_Utot Uvec) LamH LamU +
    sumN B
      (fun _ : nat =>
         Step06_Straj (INR B) (Step06_Htot Hvec) (Step06_Utot Uvec) LamH LamU)
    =
    Step06_SGA (INR B) (Step06_Htot Hvec) (Step06_Utot Uvec) (Step06_Qtot Qmat)) /\
  (forall (N : nat) (inv_N : R) (Phi : Mat) (cw : Vec),
    sumN N
      (fun i =>
         sumN N
           (fun j =>
              Phi i j * (gram_from_Phi N inv_N Phi i j * cw j)))
    =
    sumN N
      (fun j =>
         sumN N
           (fun i =>
              Phi i j * (gram_from_Phi N inv_N Phi i j * cw j)))) /\
  (forall (P : Param4) (Hdd Hdt Htt uD utau yD ytau : R)
         (Q S_cnt : nat) (ind_state : nat -> nat -> R)
         (z_next : nat -> Vec) (i k : nat),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    sumN Q (p4_w P) = 1 ->
    (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
    (let aD := (Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2) in
     let atau := (- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2) in
       (- (1 / 2) *
          ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
           - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
        - (1 / 2) * (uD * aD + utau * atau)
        = - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
       (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau
        = yD * uD + ytau * utau) /\
       (- (1 / 2) * (uD * aD + utau * atau)
        = - (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
            (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) /\
    (sumN S_cnt (fun s => sumN Q (fun q => p4_w P q * ind_state q s)) = 1 /\
     sumN S_cnt (fun s => sumN Q (fun q => p4_w P q * ind_state q s * z_next q i))
       = sumN Q (fun q => p4_w P q * z_next q i) /\
     sumN S_cnt
       (fun s => sumN Q (fun q => p4_w P q * ind_state q s * (z_next q i * z_next q k)))
       = sumN Q (fun q => p4_w P q * (z_next q i * z_next q k)))) /\
  (forall (Q : nat) (wq xi tau : nat -> R)
         (sig_pi sig_mu Btau : R),
    0 < sig_pi ->
    sig_pi < sig_mu ->
    0 <= Btau ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (0 < sig_mu ^ 2 - sig_pi ^ 2) /\
    (forall q : nat,
      xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2) =
      - (((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (xi q + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * tau q) ^ 2)
      + tau q ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))) /\
    (forall q : nat,
      xi q ^ 2 / 2 - (25 / 32) * (xi q + tau q) ^ 2 =
      - ((9 / 32) * (xi q + (25 / 9) * tau q) ^ 2)
      + (25 / 18) * tau q ^ 2) /\
    (forall q : nat, (q < Q)%nat ->
      (0 < (sig_mu / sig_pi) *
             exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)) /\
       (sig_mu / sig_pi) *
             exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2)) <=
       (sig_mu / sig_pi) *
             exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))) /\
    (sumN Q (fun q : nat =>
       wq q *
        ((sig_mu / sig_pi) *
          exp (xi q ^ 2 / 2 - (tau q + sig_mu * xi q) ^ 2 / (2 * sig_pi ^ 2))))
     <=
     (sig_mu / sig_pi) *
       exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))) /\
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
               ((z q k + dz q k) - (z_bar k + dz_bar k)))
     = M_next i k) /\
    (M_next k i = M_next i k)) /\
  (forall (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec)
         (F_star c_star inv_N : R) (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat ->
    let omega_raw := fun q => quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
    let Z_norm := sumN Q omega_raw in
    let w_R_q := fun q => omega_raw q / Z_norm in
    let P1 := span_cov_rect_base S_cnt N inv_N Phi Psi M1 in
    let P2 := span_cov_rect_base S_cnt N inv_N Phi Psi M2 in
    let K_L := gram_from_Phi N inv_N Phi in
    let K_R := gram_from_Phi N inv_N Psi in
    (forall q, 0 < omega_raw q /\ omega_raw q <= 1) /\
    (0 < Z_norm /\ sumN Q w_R_q = 1) /\
    (0 < 1 - sumN Q (fun q => (w_R_q q) ^ 2)) /\
    (frob_inner N P1 P2 =
       sumN S_cnt (fun s1 =>
         sumN S_cnt (fun s2 =>
           sumN S_cnt (fun t1 =>
             sumN S_cnt (fun t2 =>
               K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2
             )
           )
         )
       )
    )).
Proof.
  exact (conj (@v0036_ngq_step01_markov_trace_fgf)
    (conj (@v0036_ngq_step02_dirac_and_kesten_step)
    (conj (@v0036_ngq_step03_fourier_trace_split)
    (conj (@v0036_ngq_step04_trace_36_term_expansion)
    (conj (@v0036_ngq_step05_trace_Q_parameters)
    (conj (@v0036_ngq_step06_weighted_macro_split)
    (conj (@v0036_ngq_step07_kernel_span_projection)
    (conj (@v0036_ngq_step08_functional_measure_pushforward)
    (conj (@v0036_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0036_ngq_step10_frechet_covariance_evolution)
    (@v0036_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
