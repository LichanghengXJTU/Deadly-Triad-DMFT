From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0223Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0223_ngq_step01_markov_trace_fgf.
Check @v0223_ngq_step02_dirac_and_kesten_step.
Check @v0223_ngq_step03_fourier_trace_split.
Check @v0223_ngq_step04_trace_36_term_expansion.
Check @v0223_ngq_step05_trace_Q_parameters.
Check @v0223_ngq_step06_weighted_macro_split.
Check @v0223_ngq_step07_kernel_span_projection.
Check @v0223_ngq_step08_functional_measure_pushforward.
Check @v0223_ngq_step09_compact_measure_pole_elimination.
Check @v0223_ngq_step10_frechet_covariance_evolution.
Check @v0223_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0223_complete_dmft_derivation_certified :
  ((forall S_cnt p_cur P_mu,
      (forall s, (s < S_cnt)%nat ->
         sumN S_cnt (fun sp => P_mu s sp) = 1) ->
      sumN S_cnt (fun sp =>
        sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur) /\
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M : nat)
     (X_traj : Omega -> nat -> Param3),
      FGF_Z E L N M X_traj zero_sources = mkC 1 0)) /\
  (forall (N : nat) (x : Vec) (g : nat -> R -> R)
         (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R),
    dirac_eval N (fun y1 : nat =>
        dirac_eval (x y1) (fun y2 : R => g y1 y2)) = g N (x N) /\
    (let F_next := i_t + gamma * rho * F in
     let c_next_i := c_i + u_i + v_i * F in
     let c_next_j := c_j + u_j + v_j * F in
     (F_next^2 = i_t^2 + 2 * gamma * i_t * rho * F + gamma^2 * rho^2 * F^2) /\
     (c_next_i * F_next =
        (c_i + u_i) * i_t +
        ((c_i + u_i) * gamma * rho + v_i * i_t) * F +
        (v_i * gamma * rho) * F^2) /\
     (c_next_i * c_next_j =
        (c_i + u_i) * (c_j + u_j) +
        ((c_i + u_i) * v_j + v_i * (c_j + u_j)) * F +
        (v_i * v_j) * F^2) /\
     (let g_canon := 199 / 200 in
      let sp_canon := 4 / 5 in
      let h_canon := 34 / 25 in
      let base_l2 := (g_canon^2) / (sp_canon * sqrt h_canon) in
      1 < base_l2 /\ 1 < base_l2 * exp ((tau^2) / h_canon)))) /\
  (forall (N M B : nat)
         (im etaw k0 inv_BsN etapi inv_BsM
          etamu lambda gamma inv_sN inv_sM : R)
         (X Xnext Xhat : Param3)
         (blocks : nat -> Step03_Block),
    - im * Step03_stot_bracket N M B etaw k0 inv_BsN etapi inv_BsM
                  etamu lambda gamma inv_sN inv_sM X Xnext Xhat blocks
    = (- im * Step03_skin_bracket N M B etapi etamu lambda gamma
                      X Xnext Xhat blocks)
      + im * Step03_Jsum N M B gamma inv_sN inv_sM
               etaw k0 inv_BsN etapi inv_BsM X Xhat blocks) /\
  (forall (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
  (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
  S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (forall (B : nat) (eta_w eta_pi : R)
         (kc ka g h : nat -> R) (K : nat -> nat -> R),
    sumN B (fun b => sumN B (fun b' =>
      (eta_w * kc b * g b + eta_pi * ka b * h b)
      * (eta_w * kc b' * g b' + eta_pi * ka b' * h b')
      * K b b'))
    =
    sumN B (fun b => sumN B (fun b' =>
      (eta_w * kc b * g b) * (eta_w * kc b' * g b') * K b b'))
    + sumN B (fun b => sumN B (fun b' =>
      (eta_pi * ka b * h b) * (eta_pi * ka b' * h b') * K b b'))
    + sumN B (fun b => sumN B (fun b' =>
      ((eta_w * kc b * g b) * (eta_pi * ka b' * h b')
       + (eta_pi * ka b * h b) * (eta_w * kc b' * g b'))
       * K b b'))) /\
  (forall
  (N M B : nat) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : R)
  (w_R : Vec) (X Xhat : Param3)
  (yD ytau Fw Fpi Fmu : nat -> R)
  (OP : CollectiveOP) (L : ConjugateOP),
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
  INR B * Q_ww OP = sumN B (fun b => Fw b * Fw b) ->
  INR B * Q_pipi OP = sumN B (fun b => Fpi b * Fpi b) ->
  INR B * Q_mumu OP = sumN B (fun b => Fmu b * Fmu b) ->
  INR B * Q_wpi OP = sumN B (fun b => Fw b * Fpi b) ->
  INR B * Q_wmu OP = sumN B (fun b => Fw b * Fmu b) ->
  INR B * Q_pimu OP = sumN B (fun b => Fpi b * Fmu b) ->
  S_collective_pair (INR B) OP L +
  S_AC_exponent N M KB (INR B) inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
  sumN B
    (fun b =>
      S_traj_single_exponent
        (kw / sqrt (INR B)) (kpi / sqrt (INR B)) (kmu / sqrt (INR B))
        (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
  sumN B
    (fun b =>
      S_GA_expanded_RHS N M KB
        (kw / sqrt (INR B)) (Fw b) (yD b) inv_sN gamma
        (kpi / sqrt (INR B)) (Fpi b)
        (kmu / sqrt (INR B)) (Fmu b) (ytau b) inv_sM
        w_R X Xhat)) /\
  (forall (N S : nat) (inv_sN : R) (Phi : Mat) (c : Vec) (s : nat),
    inv_sN * dot N
      (fun k => inv_sN * sumN S (fun t => Phi t k * c t))
      (fun k => Phi s k)
    =
    sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * c t)) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R)
         (z_next : nat -> Vec) (i k : nat),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
    (
      (- (1 / 2) *
          ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
           (Hdd * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) ^ 2 +
            2 * Hdt * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) *
              ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
            Htt * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) ^ 2)) -
        (1 / 2) *
          (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
           utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))
       = - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2))
      /\
      (Hdd * yD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
       Hdt * (yD * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)) +
              ytau * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2))) +
       Htt * ytau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2))
       = yD * uD + ytau * utau)
      /\
      (- (1 / 2) *
          (uD * ((Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2)) +
           utau * ((- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2)))
       = - (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
           (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))
    )
    /\
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
       sumN Q (fun q => wq q * z_next q i) /\
     sumN S_cnt
       (fun s => sumN Q
          (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
       sumN Q (fun q => wq q * (z_next q i * z_next q k)))) /\
  (forall (Q : nat) (wq tau xi : nat -> R) (sig_pi sig_mu Btau : R),
    (0 < sig_pi)%R ->
    (sig_pi < sig_mu)%R ->
    (0 <= Btau)%R ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall (x0 t0 : R),
      - ((t0 + sig_mu * x0) ^ 2) / (2 * sig_pi ^ 2) + x0 ^ 2 / 2 =
      - ((sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
          (x0 + (sig_mu / (sig_mu ^ 2 - sig_pi ^ 2)) * t0) ^ 2
        + t0 ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2)))
    /\
    (forall (x0 t0 : R),
      (1 / 2) * x0 ^ 2 - (25 / 32) * (x0 + t0) ^ 2 =
      - (9 / 32) * (x0 + (25 / 9) * t0) ^ 2 + (25 / 18) * t0 ^ 2)
    /\
    (forall q, (q < Q)%nat ->
      (sig_mu / sig_pi) *
        exp (- ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2)
      <=
      (sig_mu / sig_pi) *
        exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))
    /\
    (sumN Q (fun q : nat =>
        wq q * ((sig_mu / sig_pi) *
          exp (- ((tau q + sig_mu * xi q) ^ 2) / (2 * sig_pi ^ 2) + (xi q) ^ 2 / 2)))
      <=
      (sig_mu / sig_pi) *
        exp (Btau ^ 2 / (2 * (sig_mu ^ 2 - sig_pi ^ 2))))) /\
  (forall (Q : nat) (wq : Vec) (z dz : nat -> Vec) (i k : nat),
    let z_bar := fun r => sumN Q (fun q => wq q * z q r) in
    let dz_bar := fun r => sumN Q (fun q => wq q * dz q r) in
    let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
    let C_ng := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
    let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
    let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
    (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) /\
    (sumN Q (fun q => wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) *
                        ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) /\
    (M_next k i = M_next i k)) /\
  (forall (Q S_cnt N : nat)
  (F_vec cw_norm_vec : Vec)
  (F_star c_star inv_N : R)
  (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat ->
  let omega_raw := fun q : nat =>
    quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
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
   sumN S_cnt (fun s1 : nat =>
     sumN S_cnt (fun s2 : nat =>
       sumN S_cnt (fun t1 : nat =>
         sumN S_cnt (fun t2 : nat =>
           K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))).
Proof.
  exact (conj (@v0223_ngq_step01_markov_trace_fgf)
    (conj (@v0223_ngq_step02_dirac_and_kesten_step)
    (conj (@v0223_ngq_step03_fourier_trace_split)
    (conj (@v0223_ngq_step04_trace_36_term_expansion)
    (conj (@v0223_ngq_step05_trace_Q_parameters)
    (conj (@v0223_ngq_step06_weighted_macro_split)
    (conj (@v0223_ngq_step07_kernel_span_projection)
    (conj (@v0223_ngq_step08_functional_measure_pushforward)
    (conj (@v0223_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0223_ngq_step10_frechet_covariance_evolution)
    (@v0223_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
