From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0231_ngq_step06_weighted_macro_split :
  forall (N M B : nat) (KB : KernelBlocks)
         (inv_sN inv_sM gamma kw kpi kmu : R)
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
           (kw / sqrt (INR B))
           (kpi / sqrt (INR B))
           (kmu / sqrt (INR B))
           (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B
      (fun b =>
         S_GA_expanded_RHS N M KB
           (kw / sqrt (INR B))
           (Fw b) (yD b) inv_sN gamma
           (kpi / sqrt (INR B))
           (Fpi b)
           (kmu / sqrt (INR B))
           (Fmu b) (ytau b) inv_sM w_R X Xhat).
Proof.
  intros N M B KB inv_sN inv_sM gamma kw kpi kmu
         w_R X Xhat yD ytau Fw Fpi Fmu OP L H_B.
  intros H_DD_eq H_Dtau_eq H_tautau_eq
         H_UwD_eq H_Uwtau_eq H_UpD_eq H_Upitau_eq
         H_UmD_eq H_Umutau_eq
         H_Qww_eq H_Qpipi_eq H_Qmumu_eq
         H_Qwpi_eq H_Qwmu_eq H_Qpimu_eq.
  exact
    (eq12_macro_action_three_part_split
       N M B KB inv_sN inv_sM gamma kw kpi kmu
       w_R X Xhat yD ytau Fw Fpi Fmu OP L
       H_B
       H_DD_eq H_Dtau_eq H_tautau_eq
       H_UwD_eq H_Uwtau_eq H_UpD_eq H_Upitau_eq
       H_UmD_eq H_Umutau_eq
       H_Qww_eq H_Qpipi_eq H_Qmumu_eq
       H_Qwpi_eq H_Qwmu_eq H_Qpimu_eq).
Qed.
