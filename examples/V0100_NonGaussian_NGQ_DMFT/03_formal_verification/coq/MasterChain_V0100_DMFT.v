From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0100Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0100_ngq_step01_markov_trace_fgf.
Check @v0100_ngq_step02_dirac_and_kesten_step.
Check @v0100_ngq_step03_fourier_trace_split.
Check @v0100_ngq_step04_trace_36_term_expansion.
Check @v0100_ngq_step05_trace_Q_parameters.
Check @v0100_ngq_step06_weighted_macro_split.
Check @v0100_ngq_step07_kernel_span_projection.
Check @v0100_ngq_step08_functional_measure_pushforward.
Check @v0100_ngq_step09_compact_measure_pole_elimination.
Check @v0100_ngq_step10_frechet_covariance_evolution.
Check @v0100_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0100_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega)
    (L N M : nat) (X_traj : Omega -> nat -> Param3)
    (S_cnt : nat) (eps : R) (p_cur : Vec)
    (P_pi P_mu0 : nat -> nat -> R)
    (m_pi m_mu0 sig_pi sig_mu0 a : R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_pi s sp) = 1) ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu0 s sp) = 1) ->
    sumN S_cnt p_cur = 1 ->
    (FGF_Z E L N M X_traj zero_sources = mkC 1 0) /\
    ((forall s, (s < S_cnt)%nat ->
        sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) /\
     sumN S_cnt (fun sp =>
       sumN S_cnt (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1) /\
    (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
     let pi_val := gauss_pdf m_pi sig_pi a in
     let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
     let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
     (rho_val = rho_mix_rational eps L_ratio) /\
     (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
     (1 / (1 - (1 / 4)) = 4 / 3) /\
     (mu_val * rho_val = pi_val /\
      mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val))) /\
  (forall (phi : R -> R) (Df : (R -> R) -> R)
         (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R),
    (forall G : (R -> R) -> R -> R,
       dirac_eval phi
         (fun y1 : R -> R => dirac_eval (Df y1) (fun y2 : R => G y1 y2)) =
       G phi (Df phi)) /\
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
  (forall (N M : nat)
    (B sN sM sig2 etaw etapi gamma rho Fcur Fnxt Delta Ract fstar tau i reward bmu Fhat Dhat tauhat : R)
    (X Xnext Xhat : Param3)
    (phi_v phip_v psi_v : Vec),
    0 < B ->
    0 < sN ->
    0 < sM ->
    0 < sig2 ->
    step03_LHS N M B sN sM sig2 etaw etapi gamma rho Fcur Fnxt Delta Ract fstar tau i reward bmu Fhat Dhat tauhat X Xnext Xhat phi_v phip_v psi_v =
    step03_kin N M gamma rho Fcur Fnxt i Delta reward tau bmu Fhat Dhat tauhat X Xnext Xhat +
    step03_feat N M B sN sM sig2 etaw etapi gamma rho Fcur Delta Ract fstar Dhat tauhat X Xhat phi_v phip_v psi_v) /\
  (forall (N M : nat) (KB : KernelBlocks)
  (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
  (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
  (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
  S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (forall (B : nat) (kc ka : nat -> R) (K : nat -> nat -> R),
    sumN B (fun b => sumN B (fun c => kc b * kc c * K b c))
      = sumN B (fun b => kc b * sumN B (fun c => kc c * K b c))
    /\
    sumN B (fun b => sumN B (fun c => ka b * ka c * K b c))
      = sumN B (fun b => ka b * sumN B (fun c => ka c * K b c))
    /\
    sumN B (fun b => sumN B (fun c => kc b * ka c * K b c))
      = sumN B (fun b => kc b * sumN B (fun c => ka c * K b c))) /\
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
      S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (N B : nat) (invN : R) (Phi : Mat) (c : nat -> R) (b : nat),
    sumN B (fun d => gram_from_Phi N invN Phi b d * c d)
    = invN * sumN N (fun k => Phi b k * sumN B (fun d => Phi d k * c d))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (Q S_cnt : nat)
         (wq : Vec)
         (ind_state : nat -> nat -> R)
         (z_next : nat -> Vec)
         (i k : nat),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
    ((let detH := Hdd * Htt - Hdt ^ 2 in
      let aD := (Htt * uD - Hdt * utau) / detH in
      let atau := (- Hdt * uD + Hdd * utau) / detH in
      (- (1 / 2) *
          ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
           (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2)) -
         (1 / 2) * (uD * aD + utau * atau) =
       - (1 / 2) *
          (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\
      (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) +
         Htt * ytau * atau = yD * uD + ytau * utau) /\
      (- (1 / 2) * (uD * aD + utau * atau) =
       - (1 / (2 * detH)) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) /\
     (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
      sumN S_cnt
        (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
      sumN Q (fun q => wq q * z_next q i) /\
      sumN S_cnt
        (fun s =>
           sumN Q
             (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
      sumN Q (fun q => wq q * (z_next q i * z_next q k))))) /\
  (forall (eps m_pi m_mu0 sig_pi sig_mu0 a L_r gamma : R)
         (Q B : nat) (wq rho_q : nat -> R) (rho_qb : nat -> nat -> R),
    0 < eps ->
    eps < 1 ->
    0 < sig_pi ->
    0 < sig_mu0 ->
    0 < L_r ->
    (forall q, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> 0 < rho_q q /\ rho_q q <= step09_upper eps) ->
    sumN Q (fun q => wq q * rho_q q) = 1 ->
    (forall q b, 0 <= rho_qb q b /\ rho_qb q b <= step09_upper eps) ->
    (0 < rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a /\
     rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a <= step09_upper eps) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (0 < step09_rho eps L_r /\ step09_rho eps L_r <= step09_upper eps /\
     step09_upper eps - step09_rho eps L_r =
        eps / ((1 - eps) * ((1 - eps) * L_r + eps)) /\
     0 < (1 - eps) * L_r + eps) /\
    (sumN Q (fun q => wq q * step09_prod B (fun b => rho_qb q b ^ 2))
       <= step09_prod B (fun _ => (step09_upper eps) ^ 2)) /\
    ((forall q, (q < Q)%nat -> rho_q q ^ 2 <= rho_q q / (1 - eps)) /\
     (gamma ^ 2 * sumN Q (fun q => wq q * rho_q q ^ 2)
        <= gamma ^ 2 * step09_upper eps) /\
     sumN Q (fun q => wq q * rho_q q) = 1)) /\
  (forall (Q : nat) (wq : Vec) (z dz : nat -> Vec) (i k : nat),
    let z_bar := fun r => sumN Q (fun q => wq q * z q r) in
    let dz_bar := fun r => sumN Q (fun q => wq q * dz q r) in
    let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
    let C_ng := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
    let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
    let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
    (sumN Q (fun q => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) /\
    (sumN Q (fun q => wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) * ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) /\
    (M_next k i = M_next i k)) /\
  (forall (Q S_cnt N : nat)
         (F_vec cw_norm_vec : Vec)
         (F_star c_star inv_N : R)
         (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat ->
    let omega_raw := fun q =>
      quenched_quantile_raw_weight (F_vec q) F_star (cw_norm_vec q) c_star in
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
  exact (conj (@v0100_ngq_step01_markov_trace_fgf)
    (conj (@v0100_ngq_step02_dirac_and_kesten_step)
    (conj (@v0100_ngq_step03_fourier_trace_split)
    (conj (@v0100_ngq_step04_trace_36_term_expansion)
    (conj (@v0100_ngq_step05_trace_Q_parameters)
    (conj (@v0100_ngq_step06_weighted_macro_split)
    (conj (@v0100_ngq_step07_kernel_span_projection)
    (conj (@v0100_ngq_step08_functional_measure_pushforward)
    (conj (@v0100_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0100_ngq_step10_frechet_covariance_evolution)
    (@v0100_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
