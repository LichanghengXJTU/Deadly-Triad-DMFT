From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0150Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0150_step01_fgf_and_rho_identity.
Check @v0150_step02_dirac_embedding_and_td_decomp.
Check @v0150_step03_multi_iteration_fourier_split.
Check @v0150_step04_gaussian_bilinear_expansion.
Check @v0150_step05_grouped_order_parameters.
Check @v0150_step06_macro_action_three_part_split.
Check @v0150_step07_causal_saddle_reduction.
Check @v0150_step08_dual_hst_and_langevin_grouping.
Check @v0150_step09_tilted_gaussian_and_wick_moments.
Check @v0150_step10_closed_macro_evolution_and_symmetry.

Theorem v0150_complete_dmft_derivation_certified :
  (forall (Omega : Type) (E : NormExpectation Omega)
         (L N M : nat) (X_traj : Omega -> nat -> Param3)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : Vec) (P_mu : Mat),
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    FGF_Z E L N M X_traj zero_sources = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
      sumN S_cnt p_cur) /\
  (forall {Y1 Y2 : Type} (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
    (N M : nat) (gamma : R) (phi : nat -> Vec) (w w_R : Vec)
    (s s_next : nat)
    (Bbatch etaw etapi k0 sig_pi rho Delta R_act phiw psipi : R),
    0 < INR N ->
    0 < INR M ->
    0 < Bbatch ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
       G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) +
        gamma * dot N w (phi s_next))) /\
    ((sqrt Bbatch * (etaw / (Bbatch * sqrt (INR N)))) * sqrt Bbatch *
       (rho * Delta * phiw)
     + (etapi / (Bbatch * sqrt (INR M))) *
       (k0 * force_pi sig_pi rho Delta R_act * psipi) =

     Bbatch * (etaw / (Bbatch * sqrt (INR N))) *
       (rho * Delta * phiw)
     + (etapi * k0 * rho * Delta * R_act * psipi) /
       (Bbatch * sqrt (INR M) * sig_pi ^ 2))) /\
  (forall (L N M B : nat) (gamma b_mu cw cpi cmu : R)
         (phi psi : nat -> nat -> Vec) (w_R : Vec)
         (X_path Xhat_path J_path : nat -> Param3)
         (aux_path : nat -> AuxFieldsB)
         (s_of s_next_of : nat -> nat -> nat),
    sumN L
      (fun n =>
         S_fourier_step_LHS N M B gamma b_mu cw cpi cmu
           (phi n) (psi n) w_R
           (X_path n) (X_path (S n)) (Xhat_path n)
           (J_path n) (aux_path n)
           (s_of n) (s_next_of n))
    =
    sumN L
      (fun n =>
         S_kin_src_aux_step N M B b_mu
           (X_path n) (X_path (S n)) (Xhat_path n)
           (J_path n) (aux_path n))
    +
    sumN L
      (fun n =>
         S_feature_linear_step N M B gamma cw cpi cmu
           (phi n) (psi n) w_R
           (X_path n) (Xhat_path n) (aux_path n)
           (s_of n) (s_next_of n))) /\
  (forall (D K_dim : nat) (L_mat : Mat) (q : Vec)
         (N : nat) (K : Mat) (J : Vec),
    (- (1 / 2) * sumN K_dim (fun k => (sumN D (fun i => L_mat i k * q i)) ^ 2)
       = - (1 / 2) * quad_form D (mat_mul_gram D K_dim L_mat) q)
    /\
    (sumN N (fun i => J i * sumN N (fun j => K i j * J j))
       = sumN N (fun i => sumN N (fun j => J i * K i j * J j)))) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (Bsz : nat) (kc ka : R) (omega : nat -> nat -> R)
    (Gw Gpi : nat -> R),
  S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
    (- (1 / 2) * yD^2 * h_DD N KB (inv_sN^2) gamma w_R (p_w X) - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) - (1 / 2) * ytau^2 * h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X))
    + (- (cw * Fw) * yD * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) - (cw * Fw) * ytau * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
       - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) - (cpi * Fpi) * ytau * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
       - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) - (cmu * Fmu) * ytau * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
    + (- (1 / 2) * cw^2 * (Fw * Fw) * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) - (1 / 2) * cpi^2 * (Fpi * Fpi) * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat) - (1 / 2) * cmu^2 * (Fmu * Fmu) * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat)
       - cw * cpi * (Fw * Fpi) * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat) - cw * cmu * (Fw * Fmu) * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) - cpi * cmu * (Fpi * Fmu) * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)) /\
  sumN Bsz (fun b => sumN Bsz (fun c => omega b c * (kc * Gw b) * (kc * Gw c))) =
    kc ^ 2 * sumN Bsz (fun b => sumN Bsz (fun c => omega b c * Gw b * Gw c)) /\
  sumN Bsz (fun b => sumN Bsz (fun c => omega b c * (kc * Gw b) * (ka * Gpi c))) =
    (kc * ka) * sumN Bsz (fun b => sumN Bsz (fun c => omega b c * Gw b * Gpi c)) /\
  sumN Bsz (fun b => sumN Bsz (fun c => omega b c * (ka * Gpi b) * (ka * Gpi c))) =
    ka ^ 2 * sumN Bsz (fun b => sumN Bsz (fun c => omega b c * Gpi b * Gpi c))) /\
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
  sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
  sumN B (fun b => S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat)) /\
  (forall (S N M : nat) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
    (LUwd LUwt LUpd LUpt LUmd LUmt : R)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_kernel : Vec) (inv_sN_kernel : R) (s : nat),
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD^2 * Hdd + 2 * yD * ytau * Hdt + ytau^2 * Htt) /\
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 /\
    (inv_sN_kernel * sumN N (fun j => Phi s j *
       (inv_sN_kernel * sumN S (fun t => Phi t j * c_kernel t)))
      = sumN S (fun t => gram_from_Phi N (inv_sN_kernel * inv_sN_kernel) Phi s t * c_kernel t)) /\
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - B_r * (LUwd * r_wD N KB inv_sN gamma w_R (p_w X) (p_w Xhat) + LUwt * r_wtau N M KB inv_sM (p_w Xhat) (p_pi X) (p_mu X)
             + LUpd * r_piD N M KB inv_sN gamma w_R (p_w X) (p_pi Xhat) + LUpt * r_pitau M KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat)
             + LUmd * r_muD N M KB inv_sN gamma w_R (p_w X) (p_mu Xhat) + LUmt * r_mutau M KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat))
      - (1 / 2) * (kw^2 * Qww * blin N N (mat_pp KB) (p_w Xhat) (p_w Xhat) + kpi^2 * Qpp * blin M M (mat_ss KB) (p_pi Xhat) (p_pi Xhat)
                 + kmu^2 * Qmm * blin M M (mat_ss KB) (p_mu Xhat) (p_mu Xhat) + 2 * kw * kpi * Qwp * blin N M (mat_ppsi KB) (p_w Xhat) (p_pi Xhat)
                 + 2 * kw * kmu * Qwm * blin N M (mat_ppsi KB) (p_w Xhat) (p_mu Xhat) + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    forall (N M : nat) (Xn Xnext Xhat Drift xi_step : Param3),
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
      (dot3 N M Xhat
         {| p_w := fun j => p_w Xnext j - p_w Xn j;
            p_pi := fun j => p_pi Xnext j - p_pi Xn j;
            p_mu := fun j => p_mu Xnext j - p_mu Xn j |}
       - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
       dot3 N M Xhat
         {| p_w := fun j => p_w Xnext j - (p_w Xn j + p_w Drift j + p_w xi_step j);
            p_pi := fun j => p_pi Xnext j - (p_pi Xn j + p_pi Drift j + p_pi xi_step j);
            p_mu := fun j => p_mu Xnext j - (p_mu Xn j + p_mu Drift j + p_mu xi_step j) |})) /\
  (forall (sig_pi sig_mu tau xi : R)
         (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    let h := 2 * sig_mu ^ 2 - sig_pi ^ 2 in
    h <> 0 ->
    (- (xi ^ 2) / 2 +
       2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2) =
     - (h / (2 * sig_pi ^ 2)) * (xi + (2 * sig_mu / h) * tau) ^ 2 +
       (tau ^ 2) / h)
    /\
    (let E := BSN_E Omega B2 in
     let Z1 := BSN_Z1 Omega B2 in
     let Z2 := BSN_Z2 Omega B2 in
     let tauW := fun w => mtau + s_t * Z1 w in
     let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
     let v_tau := s_t ^ 2 in
     let c_Dt := a_d * s_t in
     let v_D := a_d ^ 2 + b_d ^ 2 in
     E_val Omega E Delta = mD /\
     E_val Omega E tauW = mtau /\
     E_val Omega E (fun w => Delta w * tauW w) = mD * mtau + c_Dt /\
     E_val Omega E (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D /\
     E_val Omega E (fun w => (Delta w) ^ 2 * tauW w) =
       (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt /\
     E_val Omega E (fun w => (Delta w) ^ 2 * (tauW w) ^ 2) =
       (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) + 4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2)) /\
  (forall (D B S_cnt N : nat) (inv_N : R)
         (P A Q1 A_dyn Sigma_step Phi M1 M2 : Mat)
         (bbar p0 p1 c_start : Vec)
         (mu0 mu1 : nat -> Vec)
         (W0 W1 : nat -> Mat)
         (h_step : nat -> Vec)
         (i k j : nat),
    (0 < B)%nat ->
    (i < D)%nat ->
    (k < D)%nat ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> P r s = P s r) ->
    (forall r s, (r < D)%nat -> (s < D)%nat -> Sigma_step r s = Sigma_step s r) ->
    sumN S_cnt (fun s => p0 s + p1 s) = 1 ->
    (
      (P i k + mat_mul D P (mat_trans A) i k +
       mat_trans (mat_mul D P (mat_trans A)) i k +
       (1 / INR B) * (Q1 i k - mat_outer bbar bbar i k) +
       ((INR B - 1) / INR B) *
         (mat_mul D (mat_mul D A P) (mat_trans A) i k)
       =
       mat_mul D (mat_mul D (mat_add mat_id A) P)
         (mat_trans (mat_add mat_id A)) i k +
       (1 / INR B) *
         (Q1 i k - mat_outer bbar bbar i k -
          mat_mul D (mat_mul D A P) (mat_trans A) i k))
      /\
      (B = 1%nat ->
       mat_mul D (mat_mul D (mat_add mat_id A) P)
         (mat_trans (mat_add mat_id A)) i k +
       (1 / INR B) *
         (Q1 i k - mat_outer bbar bbar i k -
          mat_mul D (mat_mul D A P) (mat_trans A) i k)
       =
       P i k + mat_mul D P (mat_trans A) i k +
       mat_mul D A P i k + Q1 i k - mat_outer bbar bbar i k)
      /\
      (mat_trans
         (mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
            Sigma_step) i k
       =
       mat_add (mat_mul D (mat_mul D A_dyn P) (mat_trans A_dyn))
         Sigma_step i k)
      /\
      (frob_inner N
         (span_cov S_cnt N inv_N Phi M1)
         (span_cov S_cnt N inv_N Phi M2)
       =
       sumN S_cnt (fun s1 =>
         sumN S_cnt (fun s2 =>
           sumN S_cnt (fun t1 =>
             sumN S_cnt (fun t2 =>
               gram_from_Phi N inv_N Phi s1 t1 * M1 s1 s2 *
               gram_from_Phi N inv_N Phi s2 t2 * M2 t1 t2)))))
      /\
      (sumN S_cnt (fun s =>
          p0 s * (W0 s i k + mu0 s i * mu0 s k) +
          p1 s * (W1 s i k + mu1 s i * mu1 s k)) -
       (sumN S_cnt (fun s => p0 s * mu0 s i + p1 s * mu1 s i)) *
       (sumN S_cnt (fun s => p0 s * mu0 s k + p1 s * mu1 s k))
       =
       sumN S_cnt (fun s =>
          p0 s * (W0 s i k +
            (mu0 s i - sumN S_cnt (fun t => p0 t * mu0 t i + p1 t * mu1 t i)) *
            (mu0 s k - sumN S_cnt (fun t => p0 t * mu0 t k + p1 t * mu1 t k))) +
          p1 s * (W1 s i k +
            (mu1 s i - sumN S_cnt (fun t => p0 t * mu0 t i + p1 t * mu1 t i)) *
            (mu1 s k - sumN S_cnt (fun t => p0 t * mu0 t k + p1 t * mu1 t k)))))
      /\
      ((c_start i + acc_prefix B h_step i) *
       (c_start j + acc_prefix B h_step j)
       =
       c_start i * c_start j + c_start i * acc_prefix B h_step j +
       acc_prefix B h_step i * c_start j +
       sumN B (fun q =>
         acc_prefix q h_step i * h_step q j +
         h_step q i * acc_prefix q h_step j +
         h_step q i * h_step q j))
    )).
Proof.
  exact (conj (@v0150_step01_fgf_and_rho_identity)
    (conj (@v0150_step02_dirac_embedding_and_td_decomp)
    (conj (@v0150_step03_multi_iteration_fourier_split)
    (conj (@v0150_step04_gaussian_bilinear_expansion)
    (conj (@v0150_step05_grouped_order_parameters)
    (conj (@v0150_step06_macro_action_three_part_split)
    (conj (@v0150_step07_causal_saddle_reduction)
    (conj (@v0150_step08_dual_hst_and_langevin_grouping)
    (conj (@v0150_step09_tilted_gaussian_and_wick_moments)
    (@v0150_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
