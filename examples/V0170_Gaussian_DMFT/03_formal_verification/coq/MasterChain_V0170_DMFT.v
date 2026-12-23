From Coq Require Import Reals Lra Psatz Lia List FunctionalExtensionality.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction V0032_Step07_10_Saddle_Wick_ClosedEvolution.
From V0170Cert Require Import Step01 Step02 Step03 Step04 Step05 Step06 Step07 Step08 Step09 Step10.
Open Scope R_scope.

Check @v0170_step01_fgf_and_rho_identity.
Check @v0170_step02_dirac_embedding_and_td_decomp.
Check @v0170_step03_multi_iteration_fourier_split.
Check @v0170_step04_gaussian_bilinear_expansion.
Check @v0170_step05_grouped_order_parameters.
Check @v0170_step06_macro_action_three_part_split.
Check @v0170_step07_causal_saddle_reduction.
Check @v0170_step08_dual_hst_and_langevin_grouping.
Check @v0170_step09_tilted_gaussian_and_wick_moments.
Check @v0170_step10_closed_macro_evolution_and_symmetry.

Theorem v0170_complete_dmft_derivation_certified :
  (forall {Omega : Type} (E : NormExpectation Omega) (L N M D4 : nat)
         (X_traj : Omega -> nat -> Param4)
         (m_pi m_mu sig_pi sig_mu xi : R)
         (S_cnt : nat) (p_cur : Vec) (P_mu : nat -> nat -> R),
    0 < sig_pi ->
    0 < sig_mu ->
    (forall s, (s < S_cnt)%nat -> sumN S_cnt (fun sp => P_mu s sp) = 1) ->
    FGF_Z4 E L N M D4 X_traj zero_sources4 = mkC 1 0 /\
    rho_from_densities m_pi m_mu sig_pi sig_mu (m_mu + sig_mu * xi) =
      rho_expanded_tau_xi sig_pi sig_mu (m_mu - m_pi) xi /\
    sumN S_cnt (fun sp => sumN S_cnt (fun s => p_cur s * P_mu s sp)) =
      sumN S_cnt p_cur) /\
  (forall (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 -> Y2) (G : Y1 -> Y2 -> R)
         (N M : nat) (P : Param4) (phi psi : nat -> Vec)
         (w w_R : Vec) (s s_next : nat)
         (gamma eta_w eta_pi eta_f B sum_fw : R)
         (sig_pi rho Delta R_act k0 psi_s psi_p i_s : R),
    0 < INR N ->
    0 < INR M ->
    0 < B ->
    0 < sig_pi ->
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) /\
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
     / sqrt (INR N) *
       (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) /\
    (sqrt B * (eta_w / (B * sqrt (INR N))) =
     eta_w / (sqrt B * sqrt (INR N))) /\
    ((sqrt B * (eta_w / (B * sqrt (INR N)))) * (sum_fw / sqrt B) =
     (eta_w / (B * sqrt (INR N))) * sum_fw) /\
    ((eta_pi / (B * sqrt (INR M))) *
       (k0 * force_pi sig_pi rho Delta R_act * psi_s) =
     eta_pi * k0 * rho * Delta * R_act * psi_s /
       (B * sqrt (INR M) * sig_pi ^ 2)) /\
    ((eta_f / (B * sqrt (INR M))) *
       (i_s + gamma * rho * step02_f_eta M P psi s -
        step02_f_eta M P psi s_next) * psi_p =
     eta_f * psi_p *
       (i_s + gamma * rho * step02_f_eta M P psi s -
        step02_f_eta M P psi s_next) / (B * sqrt (INR M)))) /\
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
  (forall (Kvar g Jcurr : R) (N : nat) (P : Param4) (q : Vec)
         (K : nat -> nat -> R),
    Kvar <> 0 ->
    (forall i j : nat, K i j = K j i) ->
    ( - (g ^ 2 / (2 * Kvar)) - Jcurr * g =
        - ((g + Kvar * Jcurr) ^ 2 / (2 * Kvar))
          + (1 / 2) * Kvar * Jcurr ^ 2 )
    /\
    ( - ((1 / 2) *
            sumN 4%nat (fun i : nat =>
              sumN 4%nat (fun j : nat =>
                K i j * Step04_current N P q i * Step04_current N P q j)))
      =
      - ( (1 / 2) *
            ( K 0%nat 0%nat * Step04_current N P q 0%nat * Step04_current N P q 0%nat
            + K 1%nat 1%nat * Step04_current N P q 1%nat * Step04_current N P q 1%nat
            + K 2%nat 2%nat * Step04_current N P q 2%nat * Step04_current N P q 2%nat
            + K 3%nat 3%nat * Step04_current N P q 3%nat * Step04_current N P q 3%nat )
        + ( K 0%nat 1%nat * Step04_current N P q 0%nat * Step04_current N P q 1%nat
          + K 0%nat 2%nat * Step04_current N P q 0%nat * Step04_current N P q 2%nat
          + K 0%nat 3%nat * Step04_current N P q 0%nat * Step04_current N P q 3%nat
          + K 1%nat 2%nat * Step04_current N P q 1%nat * Step04_current N P q 2%nat
          + K 1%nat 3%nat * Step04_current N P q 1%nat * Step04_current N P q 3%nat
          + K 2%nat 3%nat * Step04_current N P q 2%nat * Step04_current N P q 3%nat ) ) )) /\
  (forall (N M : nat) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : R)
    (w_R : Vec) (X Xhat : Param3)
    (B : nat) (kcF kaF GwF GpiF GetaF : nat -> R) (ceta : R)
    (eta_w eta_pi eta_f sig_pi2 kc_v ka_v rho delta R_act i_sp f_s f_sp : R),
  sig_pi2 <> 0 ->
  (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
   = step05_grouped_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat)
  /\
  (sumN B (fun p => (kcF p * GwF p + kaF p * GpiF p) ^ 2 + (ceta * GetaF p) ^ 2)
   = sumN B (fun p => kcF p ^ 2 * GwF p ^ 2
                        + 2 * kcF p * kaF p * GwF p * GpiF p
                        + kaF p ^ 2 * GpiF p ^ 2
                        + ceta ^ 2 * GetaF p ^ 2))
  /\
  ((eta_f * ((i_sp - f_sp) + gamma * rho * f_s)) ^ 2
   = (eta_f ^ 2) * ((i_sp - f_sp) ^ 2 + 2 * gamma * rho * f_s * (i_sp - f_sp) + (gamma ^ 2) * (rho ^ 2) * (f_s ^ 2))
   /\
   (eta_w * kc_v * rho * delta) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))
   = (eta_w * eta_f) * (kc_v * rho * delta * (i_sp - f_sp) + gamma * kc_v * (rho ^ 2) * delta * f_s)
   /\
   ((eta_pi / sig_pi2) * ka_v * rho * delta * R_act) * (eta_f * ((i_sp - f_sp) + gamma * rho * f_s))
   = (eta_pi * eta_f / sig_pi2) * (ka_v * rho * delta * R_act * (i_sp - f_sp) + gamma * ka_v * (rho ^ 2) * delta * R_act * f_s))) /\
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
  H_DD OP = h_DD N KB (inv_sN^2) gamma w_R (p_w X) ->
  H_Dtau OP = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
  H_tautau OP = h_tautau M KB (inv_sM^2) (p_pi X) (p_mu X) ->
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
  (forall (S N M : nat)
         (inv_sN inv_sM : R)
         (Phi Psi : Mat)
         (C4 : Param4)
         (KB : KernelBlocks)
         (B_r gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : R)
         (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : R)
         (LUwd LUwt LUpd LUpt LUmd LUmt : R)
         (w_R : Vec) (X Xhat : Param3)
         (s : nat),
    (Step07_proj S N inv_sN Phi (Step07_feature S N inv_sN Phi (p4_w C4)) s =
      sumN S (fun t => gram_from_Phi N (inv_sN * inv_sN) Phi s t * p4_w C4 t)) /\
    (Step07_proj S M inv_sM Psi (Step07_feature S M inv_sM Psi (p4_pi C4)) s =
      sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * p4_pi C4 t)) /\
    (Step07_proj S M inv_sM Psi (Step07_feature S M inv_sM Psi (p4_mu C4)) s =
      sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * p4_mu C4 t)) /\
    (Step07_proj S M inv_sM Psi (Step07_feature S M inv_sM Psi (p4_aux C4)) s =
      sumN S (fun t => gram_from_Phi M (inv_sM * inv_sM) Psi s t * p4_aux C4 t)) /\
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      - (1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) /\
    (S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) /\
    (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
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
                 + 2 * kpi * kmu * Qpm * blin M M (mat_ss KB) (p_pi Xhat) (p_mu Xhat)))) /\
  (forall (Hdd Hdt Htt uD utau yD ytau : R),
    Hdd * Htt - Hdt ^ 2 <> 0 ->
    forall (N M D4 : nat) (Xn Xnext Xhat Drift xi_step : Param4),
      (let detH := Hdd * Htt - Hdt ^ 2 in
       let aD := (Htt * uD - Hdt * utau) / detH in
       let atau := (- Hdt * uD + Hdd * utau) / detH in
       (- (1 / 2) * ((Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2)
                      - (Hdd * aD ^ 2 + 2 * Hdt * aD * atau + Htt * atau ^ 2))
          - (1 / 2) * (uD * aD + utau * atau) =
        - (1 / 2) * (Hdd * yD ^ 2 + 2 * Hdt * yD * ytau + Htt * ytau ^ 2))
       /\ (Hdd * yD * aD + Hdt * (yD * atau + ytau * aD) + Htt * ytau * atau =
           yD * uD + ytau * utau)
       /\ (- (1 / 2) * (uD * aD + utau * atau) =
           - (1 / (2 * detH)) *
             (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2)))
      /\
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
  (forall (sig_pi sig_mu tau xi : R)
         (Omega : Type) (B2 : BiStdNormal Omega)
         (mD mtau s_t a_d b_d : R),
    sig_pi <> 0 ->
    (2 * sig_mu ^ 2 - sig_pi ^ 2) <> 0 ->
    (- (xi ^ 2) / 2 +
       2 * (- ((tau + sig_mu * xi) ^ 2) / (2 * sig_pi ^ 2) + (xi ^ 2) / 2) =
       - ((2 * sig_mu ^ 2 - sig_pi ^ 2) / (2 * sig_pi ^ 2)) *
           (xi + (2 * sig_mu / (2 * sig_mu ^ 2 - sig_pi ^ 2)) * tau) ^ 2 +
         (tau ^ 2) / (2 * sig_mu ^ 2 - sig_pi ^ 2)) /\
    (let E := BSN_E Omega B2 in
     let Z1 := BSN_Z1 Omega B2 in
     let Z2 := BSN_Z2 Omega B2 in
     let tau' := fun w => mtau + s_t * Z1 w in
     let Delta := fun w => mD + a_d * Z1 w + b_d * Z2 w in
     let v_tau := s_t ^ 2 in
     let c_Dt := a_d * s_t in
     let v_D := a_d ^ 2 + b_d ^ 2 in
     E_val Omega E Delta = mD /\
     E_val Omega E tau' = mtau /\
     E_val Omega E (fun w => Delta w * tau' w) = mD * mtau + c_Dt /\
     E_val Omega E (fun w => (Delta w) ^ 2) = mD ^ 2 + v_D /\
     E_val Omega E (fun w => (Delta w) ^ 2 * tau' w) =
       (mD ^ 2 + v_D) * mtau + 2 * mD * c_Dt /\
     E_val Omega E (fun w => (Delta w) ^ 2 * (tau' w) ^ 2) =
       (mD ^ 2 + v_D) * (mtau ^ 2 + v_tau) +
       4 * mD * mtau * c_Dt + 2 * c_Dt ^ 2)) /\
  (forall
    (D30 B30 : nat) (P30 A30 Q1_30 : Mat) (bbar30 : Vec) (i30 k30 : nat)
    (D45 : nat) (P45 A_dyn45 Sigma45 : Mat) (i45 k45 : nat)
    (S32 N32 : nat) (inv_N32 : R) (Phi32 M1_32 M2_32 : Mat)
    (S34 : nat) (p0_34 p1_34 : Vec) (mu0_34 mu1_34 : nat -> Vec)
    (W0_34 W1_34 : nat -> Mat) (i34 k34 : nat)
    (B37 : nat) (c_start37 : Vec) (h_step37 : nat -> Vec) (i37 j37 : nat),
    (0 < B30)%nat ->
    (i30 < D30)%nat ->
    (k30 < D30)%nat ->
    (forall r s : nat, (r < D30)%nat -> (s < D30)%nat -> P30 r s = P30 s r) ->
    (i45 < D45)%nat ->
    (k45 < D45)%nat ->
    (forall r s : nat, (r < D45)%nat -> (s < D45)%nat -> P45 r s = P45 s r) ->
    (forall r s : nat, (r < D45)%nat -> (s < D45)%nat -> Sigma45 r s = Sigma45 s r) ->
    sumN S34 (fun s => p0_34 s + p1_34 s) = 1 ->
    (
      (
        P30 i30 k30
        + mat_mul D30 P30 (mat_trans A30) i30 k30
        + mat_trans (mat_mul D30 P30 (mat_trans A30)) i30 k30
        + (1 / INR B30) * (Q1_30 i30 k30 - (mat_outer bbar30 bbar30) i30 k30)
        + ((INR B30 - 1) / INR B30) *
            (mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) i30 k30)
        =
        mat_mul D30 (mat_mul D30 (mat_add mat_id A30) P30)
          (mat_trans (mat_add mat_id A30)) i30 k30
        + (1 / INR B30) *
            (Q1_30 i30 k30 - (mat_outer bbar30 bbar30) i30 k30
              - mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) i30 k30)
      ) /\
      (
        B30 = 1%nat ->
        mat_mul D30 (mat_mul D30 (mat_add mat_id A30) P30)
          (mat_trans (mat_add mat_id A30)) i30 k30
        + (1 / INR B30) *
            (Q1_30 i30 k30 - (mat_outer bbar30 bbar30) i30 k30
              - mat_mul D30 (mat_mul D30 A30 P30) (mat_trans A30) i30 k30)
        =
        P30 i30 k30
        + mat_mul D30 P30 (mat_trans A30) i30 k30
        + mat_mul D30 A30 P30 i30 k30
        + Q1_30 i30 k30
        - (mat_outer bbar30 bbar30) i30 k30
      )
    ) /\
    (
      mat_trans
        (mat_add (mat_mul D45 (mat_mul D45 A_dyn45 P45) (mat_trans A_dyn45))
                 Sigma45) i45 k45
      =
      (mat_add (mat_mul D45 (mat_mul D45 A_dyn45 P45) (mat_trans A_dyn45))
               Sigma45) i45 k45
    ) /\
    (
      sumN S34 (fun s : nat =>
        p0_34 s * (W0_34 s i34 k34 + mu0_34 s i34 * mu0_34 s k34)
        + p1_34 s * (W1_34 s i34 k34 + mu1_34 s i34 * mu1_34 s k34))
      - (sumN S34 (fun s : nat =>
           p0_34 s * mu0_34 s i34 + p1_34 s * mu1_34 s i34))
        * (sumN S34 (fun s : nat =>
           p0_34 s * mu0_34 s k34 + p1_34 s * mu1_34 s k34))
      =
      sumN S34 (fun s : nat =>
        p0_34 s *
          (W0_34 s i34 k34
            + (mu0_34 s i34 -
                sumN S34 (fun t : nat =>
                  p0_34 t * mu0_34 t i34 + p1_34 t * mu1_34 t i34))
              * (mu0_34 s k34 -
                sumN S34 (fun t : nat =>
                  p0_34 t * mu0_34 t k34 + p1_34 t * mu1_34 t k34)))
        + p1_34 s *
          (W1_34 s i34 k34
            + (mu1_34 s i34 -
                sumN S34 (fun t : nat =>
                  p0_34 t * mu0_34 t i34 + p1_34 t * mu1_34 t i34))
              * (mu1_34 s k34 -
                sumN S34 (fun t : nat =>
                  p0_34 t * mu0_34 t k34 + p1_34 t * mu1_34 t k34))))
    ) /\
    (
      (c_start37 i37 + acc_prefix B37 h_step37 i37)
        * (c_start37 j37 + acc_prefix B37 h_step37 j37)
      =
      c_start37 i37 * c_start37 j37
      + c_start37 i37 * acc_prefix B37 h_step37 j37
      + acc_prefix B37 h_step37 i37 * c_start37 j37
      + sumN B37 (fun k : nat =>
          acc_prefix k h_step37 i37 * h_step37 k j37
          + h_step37 k i37 * acc_prefix k h_step37 j37
          + h_step37 k i37 * h_step37 k j37)
    ) /\
    (
      frob_inner N32
        (span_cov S32 N32 inv_N32 Phi32 M1_32)
        (span_cov S32 N32 inv_N32 Phi32 M2_32)
      =
      sumN S32 (fun s1 : nat =>
        sumN S32 (fun s2 : nat =>
          sumN S32 (fun t1 : nat =>
            sumN S32 (fun t2 : nat =>
              gram_from_Phi N32 inv_N32 Phi32 s1 t1
              * M1_32 s1 s2
              * gram_from_Phi N32 inv_N32 Phi32 s2 t2
              * M2_32 t1 t2))))
    )).
Proof.
  exact (conj (@v0170_step01_fgf_and_rho_identity)
    (conj (@v0170_step02_dirac_embedding_and_td_decomp)
    (conj (@v0170_step03_multi_iteration_fourier_split)
    (conj (@v0170_step04_gaussian_bilinear_expansion)
    (conj (@v0170_step05_grouped_order_parameters)
    (conj (@v0170_step06_macro_action_three_part_split)
    (conj (@v0170_step07_causal_saddle_reduction)
    (conj (@v0170_step08_dual_hst_and_langevin_grouping)
    (conj (@v0170_step09_tilted_gaussian_and_wick_moments)
    (@v0170_step10_closed_macro_evolution_and_symmetry)))))))))).
Qed.
