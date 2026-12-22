From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Theorem v0071_step06_macro_action_three_part_split
  (NN MM BBB : nat) (KB : KernelBlocks)
  (inv_sN inv_sM gamma kw kpi kmu : R)
  (w_R : Vec) (X Xhat : Param3)
  (yD ytau Fw Fpi Fmu : nat -> R)
  (OP : CollectiveOP) (L : ConjugateOP) :
  (0 < BBB)%nat ->
  H_DD OP = h_DD NN KB (inv_sN ^ 2) gamma w_R (p_w X) ->
  H_Dtau OP = h_Dtau NN MM KB (inv_sN * inv_sM) gamma w_R (p_w X) (p_pi X) (p_mu X) ->
  H_tautau OP = h_tautau MM KB (inv_sM ^ 2) (p_pi X) (p_mu X) ->
  U_wD OP = r_wD NN KB inv_sN gamma w_R (p_w X) (p_w Xhat) ->
  U_wtau OP = r_wtau NN MM KB inv_sM (p_w Xhat) (p_pi X) (p_mu X) ->
  U_piD OP = r_piD NN MM KB inv_sN gamma w_R (p_w X) (p_pi Xhat) ->
  U_pitau OP = r_pitau MM KB inv_sM (p_pi X) (p_mu X) (p_pi Xhat) ->
  U_muD OP = r_muD NN MM KB inv_sN gamma w_R (p_w X) (p_mu Xhat) ->
  U_mutau OP = r_mutau MM KB inv_sM (p_pi X) (p_mu X) (p_mu Xhat) ->
  INR BBB * Q_ww OP = sumN BBB (fun b => Fw b * Fw b) ->
  INR BBB * Q_pipi OP = sumN BBB (fun b => Fpi b * Fpi b) ->
  INR BBB * Q_mumu OP = sumN BBB (fun b => Fmu b * Fmu b) ->
  INR BBB * Q_wpi OP = sumN BBB (fun b => Fw b * Fpi b) ->
  INR BBB * Q_wmu OP = sumN BBB (fun b => Fw b * Fmu b) ->
  INR BBB * Q_pimu OP = sumN BBB (fun b => Fpi b * Fmu b) ->
  S_collective_pair (INR BBB) OP L +
  S_AC_exponent NN MM KB (INR BBB) inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
  sumN BBB (fun b =>
    S_traj_single_exponent
      (kw / sqrt (INR BBB)) (kpi / sqrt (INR BBB)) (kmu / sqrt (INR BBB))
      (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
  sumN BBB (fun b =>
    S_GA_expanded_RHS NN MM KB
      (kw / sqrt (INR BBB)) (Fw b) (yD b) inv_sN gamma
      (kpi / sqrt (INR BBB)) (Fpi b) (kmu / sqrt (INR BBB)) (Fmu b)
      (ytau b) inv_sM w_R X Xhat).
Proof.
  exact (eq12_macro_action_three_part_split NN MM BBB KB inv_sN inv_sM gamma kw kpi kmu w_R X Xhat yD ytau Fw Fpi Fmu OP L).
Qed.
