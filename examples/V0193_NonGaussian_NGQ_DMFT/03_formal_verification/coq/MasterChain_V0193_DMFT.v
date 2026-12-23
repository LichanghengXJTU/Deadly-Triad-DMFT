From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0193Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0193_ngq_step01_markov_trace_fgf.
Check @v0193_ngq_step02_dirac_and_kesten_step.
Check @v0193_ngq_step03_fourier_trace_split.
Check @v0193_ngq_step04_trace_36_term_expansion.
Check @v0193_ngq_step05_trace_Q_parameters.
Check @v0193_ngq_step06_weighted_macro_split.
Check @v0193_ngq_step07_kernel_span_projection.
Check @v0193_ngq_step08_functional_measure_pushforward.
Check @v0193_ngq_step09_compact_measure_pole_elimination.
Check @v0193_ngq_step10_frechet_covariance_evolution.
Check @v0193_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0193_complete_dmft_derivation_certified :
  ((forall (S_cnt : nat) (p_cur : nat -> R) (P_mu : nat -> nat -> R),
      (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
      sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) = sumN S_cnt p_cur) /\
  (forall (Omega : Type) (E : NormExpectation Omega) (L N M D4 : nat)
      (X_traj : Omega -> nat -> Param4),
      FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0)) /\
  ((forall (G : R -> R -> R) (A : (R -> R -> R) -> R),
      dirac_eval G A = A G) /\
  (forall (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R),
      let F_next := i_t + gamma * rho * F in
      let c_next_i := c_i + u_i + v_i * F in
      let c_next_j := c_j + u_j + v_j * F in
      (F_next ^ 2 =
         i_t ^ 2 + 2 * gamma * i_t * rho * F +
         (gamma ^ 2) * (rho ^ 2) * (F ^ 2)) /\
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
       1 < base_l2 /\ 1 < base_l2 * exp ((tau ^ 2) / h_canon)))) /\
  (forall (N M : nat)
         (invN invM gamma rho Fhat Fcur Fnext inex Delt r Deltahat tauval cmu tauhat Xhateta etaNext etaCur : R)
         (X : Param4) (phi phi_prime psi : Vec),
    step03_S_total N M invN invM gamma rho Fhat Fcur Fnext inex Delt r Deltahat tauval cmu tauhat
      Xhateta etaNext etaCur (step03_G_eta M invM X psi) X phi phi_prime psi =
    step03_S_kin gamma rho Fhat Fcur Fnext inex Delt r Deltahat tauval cmu tauhat
      Xhateta etaNext etaCur (step03_G_eta M invM X psi)
    + step03_S_feat N M invN invM gamma Deltahat tauhat X phi phi_prime psi) /\
  (forall (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
  (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
  S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (forall (B M : nat) (eta : Vec) (psi : nat -> Vec)
         (Fb : nat -> R) (u v : R),
    (0 < B)%nat ->
    (1 / INR B) *
      sumN B (fun b : nat =>
        (Fb b * u + Step05_f_eta M eta psi b * v) *
        (Fb b * u + Step05_f_eta M eta psi b * v))
    = ((1 / INR B) * sumN B (fun b : nat => Fb b * Fb b)) * u ^ 2
      + 2 * ((1 / INR B) * sumN B (fun b : nat => Fb b * Step05_f_eta M eta psi b)) * u * v
      + ((1 / INR B) * sumN B (fun b : nat => Step05_f_eta M eta psi b * Step05_f_eta M eta psi b)) * v ^ 2) /\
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
  (forall (N M S_cnt n : nat) (inv_sN inv_sM eta_mu b_mu : R)
         (Phi Psi : Mat) (cw cp cmu ce : Vec) (s : nat),
    (inv_sN * sumN N
        (fun k => (inv_sN * sumN S_cnt (fun t => Phi t k * cw t)) * Phi s k)
     = sumN S_cnt
        (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * cw t))
    /\
    (inv_sM * sumN M
        (fun k => (inv_sM * sumN S_cnt (fun t => Psi t k * cp t)) * Psi s k)
     = sumN S_cnt
        (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cp t))
    /\
    ((1 - eta_mu) ^ n * b_mu +
       inv_sM * sumN M
         (fun k => (inv_sM * sumN S_cnt (fun t => Psi t k * cmu t)) * Psi s k)
     = (1 - eta_mu) ^ n * b_mu +
       sumN S_cnt
         (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * cmu t))
    /\
    (1 +
       inv_sM * sumN M
         (fun k => (inv_sM * sumN S_cnt (fun t => Psi t k * ce t)) * Psi s k)
     = 1 +
       sumN S_cnt
         (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * ce t))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
  (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R)
  (z_next : nat -> Vec) (i k : nat),
    (let detH := Hdd * Htt - Hdt ^ 2 in
   detH <> 0 ->
   let aD := (Htt * uD - Hdt * utau) / detH in
   let atau := (- Hdt * uD + Hdd * utau) / detH in
   (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
                   (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2)) -
        (1 / 2) * (uD * aD + utau * atau) =
        - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
   (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) /\
   (- (1 / 2) * (uD * aD + utau * atau) =
        - (1 / (2 * detH)) * (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) /\
  (sumN Q wq = 1 ->
   (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
   sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
   sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
     sumN Q (fun q => wq q * z_next q i) /\
   sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
     sumN Q (fun q => wq q * (z_next q i * z_next q k)))) /\
  (forall (Q : nat) (wq tau xi : nat -> R) (Btau : R),
    sumN Q wq = 1 ->
    0 <= Btau ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    (forall q, (q < Q)%nat -> Rabs (tau q) <= Btau) ->
    (forall q, (q < Q)%nat ->
       Step09_L (xi q) (tau q) =
       - (9 / 32) * (xi q + (25 / 9) * tau q) ^ 2
         + (25 / 18) * (tau q) ^ 2) /\
    (forall q, (q < Q)%nat ->
       Step09_L (xi q) (tau q) <= (25 / 18) * (tau q) ^ 2) /\
    sumN Q (fun q => wq q * Step09_rho (xi q) (tau q))
      <= Step09_bound Btau) /\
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
  (forall (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec)
         (F_star c_star inv_N : R)
         (Phi Psi M1 M2 : Mat) (z4 : nat -> Param4),
    (2 <= Q)%nat ->
    let omega_raw :=
      fun q => quenched_quantile_raw_weight (F_vec q) F_star
                 (cw_norm_vec q) c_star in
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
               K_L s1 t1 * M1 s1 s2 * K_R s2 t2 * M2 t1 t2)))))).
Proof.
  exact (conj (@v0193_ngq_step01_markov_trace_fgf)
    (conj (@v0193_ngq_step02_dirac_and_kesten_step)
    (conj (@v0193_ngq_step03_fourier_trace_split)
    (conj (@v0193_ngq_step04_trace_36_term_expansion)
    (conj (@v0193_ngq_step05_trace_Q_parameters)
    (conj (@v0193_ngq_step06_weighted_macro_split)
    (conj (@v0193_ngq_step07_kernel_span_projection)
    (conj (@v0193_ngq_step08_functional_measure_pushforward)
    (conj (@v0193_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0193_ngq_step10_frechet_covariance_evolution)
    (@v0193_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
