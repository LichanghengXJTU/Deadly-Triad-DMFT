From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0123Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10 Step11.
Open Scope R_scope.

Check @v0123_ngq_step01_markov_trace_fgf.
Check @v0123_ngq_step02_dirac_and_kesten_step.
Check @v0123_ngq_step03_fourier_trace_split.
Check @v0123_ngq_step04_trace_36_term_expansion.
Check @v0123_ngq_step05_trace_Q_parameters.
Check @v0123_ngq_step06_weighted_macro_split.
Check @v0123_ngq_step07_kernel_span_projection.
Check @v0123_ngq_step08_functional_measure_pushforward.
Check @v0123_ngq_step09_compact_measure_pole_elimination.
Check @v0123_ngq_step10_frechet_covariance_evolution.
Check @v0123_ngq_step11_cramer_quenched_and_gram_isometry.

Theorem v0123_complete_dmft_derivation_certified :
  (forall (Omega : Type) (E : NormExpectation Omega)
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
    ( ((forall s, (s < S_cnt)%nat ->
          sumN S_cnt (fun sp => P_mix_kernel eps P_pi P_mu0 s sp) = 1) /\
       sumN S_cnt (fun sp => sumN S_cnt
          (fun s => p_cur s * P_mix_kernel eps P_pi P_mu0 s sp)) = 1) /\
      (let L_ratio := likelihood_pi_over_mu0 sig_pi sig_mu0 (a - m_pi) (a - m_mu0) in
       let pi_val := gauss_pdf m_pi sig_pi a in
       let mu_val := mu_mix_pdf eps m_pi m_mu0 sig_pi sig_mu0 a in
       let rho_val := rho_mix_from_densities eps m_pi m_mu0 sig_pi sig_mu0 a in
       (rho_val = rho_mix_rational eps L_ratio) /\
       (0 < rho_val /\ rho_val <= 1 / (1 - eps)) /\
       (1 / (1 - (1 / 4)) = 4 / 3) /\
       (mu_val * rho_val = pi_val /\
        mu_val * (rho_val ^ 2) <= (1 / (1 - eps)) * pi_val)) )) /\
  (forall (G : R -> R -> R) (t1 : R) (t2 : R -> R)
         (i_t gamma rho F c_i c_j u_i u_j v_i v_j tau : R),
    dirac_eval G (fun H => H t1 (t2 t1)) = G t1 (t2 t1) /\
    Step02_kesten_goal i_t gamma rho F c_i c_j u_i u_j v_i v_j tau) /\
  (forall (N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> Vec) (w_R : Vec)
         (X Xnext Xhat J : Param3) (aux : AuxFieldsB)
         (s_of s_next_of : nat -> nat),
    S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
      phi psi w_R X Xnext Xhat J aux s_of s_next_of =
    S_kin_src_aux_step N M B b_mu X Xnext Xhat J aux +
    S_feature_linear_step N M B gamma cw cpi cmu
      phi psi w_R X Xhat aux s_of s_next_of) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3),
    (forall i j, (i < N)%nat -> (j < N)%nat -> mat_pp KB i j = mat_pp KB j i) ->
    (forall i j, (i < M)%nat -> (j < M)%nat -> mat_ss KB i j = mat_ss KB j i) ->
    S_GA_compact_LHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat) /\
  (forall (B : nat) (K : nat -> nat -> R)
         (aw ap kc ka : nat -> R),
    (forall b bp, K b bp = K bp b) ->
    (Step05_Qww B K aw kc =
       sumN B (fun b => sumN B (fun bp =>
         (kc b * aw b) * (kc bp * aw bp) * K b bp)))
    /\ (Step05_Qpp B K ap ka =
       sumN B (fun b => sumN B (fun bp =>
         (ka b * ap b) * (ka bp * ap bp) * K b bp)))
    /\ (Step05_Qwp B K aw ap kc ka =
       sumN B (fun b => sumN B (fun bp =>
         (kc b * aw b) * (ka bp * ap bp) * K b bp)))
    /\ (Step05_Qtot B K aw ap kc ka =
        Step05_Qmix B K aw ap kc ka)) /\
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
  (forall (N B n : nat) (inv_sN : R) (Phi : Mat)
         (u v : Vec) (Kphi : Mat) (F_n : nat -> R) (a_w : Mat),
    (sumN N (fun i =>
       sumN N (fun j =>
         gram_from_Phi N (inv_sN * inv_sN) Phi i j * u i * v j))
     =
     sumN N (fun j =>
       v j * sumN N (fun i =>
         gram_from_Phi N (inv_sN * inv_sN) Phi i j * u i)))
    /\
    (sumN N (fun i =>
       Kphi n i * sumN B (fun b => F_n b * a_w b i))
     =
     sumN B (fun b =>
       F_n b * sumN N (fun i => Kphi n i * a_w b i)))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R)
         (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R)
         (z_next : nat -> Vec) (i k : nat),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    sumN Q wq = 1 ->
    (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
    (let aD := (Htt * uD - Hdt * utau) / (Hdd * Htt - Hdt ^ 2) in
     let atau := (- Hdt * uD + Hdd * utau) / (Hdd * Htt - Hdt ^ 2) in
     (- (1 / 2) *
          ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2) -
           (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
        - (1 / 2) * (uD * aD + utau * atau) =
        - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)) /\ 
     (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
        yD * uD + ytau * utau) /\ 
     (- (1 / 2) * (uD * aD + utau * atau) =
        - (1 / (2 * (Hdd * Htt - Hdt ^ 2))) *
          (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))
    /\ 
    (sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\ 
     sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
       sumN Q (fun q => wq q * z_next q i) /\ 
     sumN S_cnt
       (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
       sumN Q (fun q => wq q * (z_next q i * z_next q k)))) /\
  (forall (Q : nat) (wq f : nat -> R)
         (C gamma sigma_pi sigma_mu0 m_pi m_mu0 a : R) (Bnat : nat),
    0 < gamma ->
    0 < sigma_pi ->
    0 < sigma_mu0 ->
    (forall q : nat, (q < Q)%nat -> 0 <= wq q) ->
    sumN Q wq = 1 ->
    (forall q : nat, (q < Q)%nat -> f q <= C) ->
    (forall L : R, 0 < L ->
       let r := L / ((1 - (1 / 4)) * L + (1 / 4)) in
       0 < r /\ r <= 4 / 3 /\
       (1 / (1 - (1 / 4)) - r =
        (1 / 4) / ((1 - (1 / 4)) * ((1 - (1 / 4)) * L + (1 / 4))))) /\
    (rho_mix_from_densities (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a =
       rho_mix_rational (1 / 4)
         (likelihood_pi_over_mu0 sigma_pi sigma_mu0 (a - m_pi) (a - m_mu0))) /\
    (0 < rho_mix_from_densities (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a /\
     rho_mix_from_densities (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a <= 4 / 3) /\
    (mu_mix_pdf (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a *
       rho_mix_from_densities (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a =
     gauss_pdf m_pi sigma_pi a /\
     mu_mix_pdf (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a *
       (rho_mix_from_densities (1 / 4) m_pi m_mu0 sigma_pi sigma_mu0 a ^ 2) <=
     (4 / 3) * gauss_pdf m_pi sigma_pi a) /\
    (sumN Q (fun q : nat => wq q * f q) <= C) /\
    (1 / (1 - (1 / 4)) = 4 / 3) /\
    (gamma ^ 2 * (1 / (1 - (1 / 4))) = (4 / 3) * gamma ^ 2) /\
    (((1 / (1 - (1 / 4))) ^ 2) ^ Bnat = ((4 / 3) ^ 2) ^ Bnat)) /\
  (forall (Q : nat) (wq : Vec) (z dz : nat -> Vec) (i k : nat),
    let z_bar := fun r : nat => sumN Q (fun q : nat => wq q * z q r) in
  let dz_bar := fun r : nat => sumN Q (fun q : nat => wq q * dz q r) in
  let Sig_zz := fun (r s : nat) =>
    sumN Q (fun q : nat => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
  let C_ng := fun (r s : nat) =>
    sumN Q (fun q : nat => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
  let Sig_dd := fun (r s : nat) =>
    sumN Q (fun q : nat => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
  let M_next := fun (r s : nat) =>
    Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
  (sumN Q (fun q : nat => wq q * (z q i + dz q i)) = z_bar i + dz_bar i) /\
  (sumN Q (fun q : nat =>
      wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) *
             ((z q k + dz q k) - (z_bar k + dz_bar k))) = M_next i k) /\
  (M_next k i = M_next i k)) /\
  (forall (Q S_cnt N : nat) (F_vec cw_norm_vec : Vec)
         (F_star c_star inv_N : R)
         (Phi Psi M1 M2 : Mat),
    (2 <= Q)%nat ->
    (sumN Q
       (fun q =>
          quenched_quantile_raw_weight (F_vec q) F_star
            (cw_norm_vec q) c_star /
          sumN Q
            (fun r =>
               quenched_quantile_raw_weight (F_vec r) F_star
                 (cw_norm_vec r) c_star)) = 1) /\
    (0 < 1 -
         sumN Q
           (fun q =>
              (quenched_quantile_raw_weight (F_vec q) F_star
                 (cw_norm_vec q) c_star /
               sumN Q
                 (fun r =>
                    quenched_quantile_raw_weight (F_vec r) F_star
                      (cw_norm_vec r) c_star)) ^ 2)) /\
    (frob_inner N
       (span_cov_rect_base S_cnt N inv_N Phi Psi M1)
       (span_cov_rect_base S_cnt N inv_N Phi Psi M2) =
     sumN S_cnt (fun s1 =>
       sumN S_cnt (fun s2 =>
         sumN S_cnt (fun t1 =>
           sumN S_cnt (fun t2 =>
             gram_from_Phi N inv_N Phi s1 t1 *
             M1 s1 s2 *
             gram_from_Phi N inv_N Psi s2 t2 *
             M2 t1 t2)))))).
Proof.
  exact (conj (@v0123_ngq_step01_markov_trace_fgf)
    (conj (@v0123_ngq_step02_dirac_and_kesten_step)
    (conj (@v0123_ngq_step03_fourier_trace_split)
    (conj (@v0123_ngq_step04_trace_36_term_expansion)
    (conj (@v0123_ngq_step05_trace_Q_parameters)
    (conj (@v0123_ngq_step06_weighted_macro_split)
    (conj (@v0123_ngq_step07_kernel_span_projection)
    (conj (@v0123_ngq_step08_functional_measure_pushforward)
    (conj (@v0123_ngq_step09_compact_measure_pole_elimination)
    (conj (@v0123_ngq_step10_frechet_covariance_evolution)
    (@v0123_ngq_step11_cramer_quenched_and_gram_isometry))))))))))).
Qed.
