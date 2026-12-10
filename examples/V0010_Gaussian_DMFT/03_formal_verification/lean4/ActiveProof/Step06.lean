import DMFTFoundations

noncomputable section

namespace V0010Cert

open DMFTFoundations

theorem v0010_step06_macro_action_three_part_split
    (N M B : ℕ) (KB : KernelBlocks) (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP) (hB : 0 < B)
    (hH_DD : OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w)
    (hH_Dtau : OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu)
    (hH_tautau : OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
    (hU_wD : OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w)
    (hU_wtau : OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu)
    (hU_piD : OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi)
    (hU_pitau : OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi)
    (hU_muD : OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu)
    (hU_mutau : OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
    (hQ_ww : (B : ℝ) * OP.Q_ww = sumN B (fun b => Fw b * Fw b))
    (hQ_pipi : (B : ℝ) * OP.Q_pipi = sumN B (fun b => Fpi b * Fpi b))
    (hQ_mumu : (B : ℝ) * OP.Q_mumu = sumN B (fun b => Fmu b * Fmu b))
    (hQ_wpi : (B : ℝ) * OP.Q_wpi = sumN B (fun b => Fw b * Fpi b))
    (hQ_wmu : (B : ℝ) * OP.Q_wmu = sumN B (fun b => Fw b * Fmu b))
    (hQ_pimu : (B : ℝ) * OP.Q_pimu = sumN B (fun b => Fpi b * Fmu b)) :
    S_collective_pair (B : ℝ) OP L +
      S_AC_exponent N M KB (B : ℝ) inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
      sumN B (fun b =>
        S_traj_single_exponent
          (kw / Real.sqrt (B : ℝ))
          (kpi / Real.sqrt (B : ℝ))
          (kmu / Real.sqrt (B : ℝ))
          (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b =>
      S_GA_expanded_RHS N M KB
        (kw / Real.sqrt (B : ℝ))
        (Fw b) (yD b) inv_sN gamma
        (kpi / Real.sqrt (B : ℝ))
        (Fpi b)
        (kmu / Real.sqrt (B : ℝ))
        (Fmu b) (ytau b) inv_sM w_R X Xhat) := by
  exact eq12_macro_action_three_part_split
    N M B KB inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
    yD ytau Fw Fpi Fmu OP L hB
    hH_DD hH_Dtau hH_tautau
    hU_wD hU_wtau hU_piD hU_pitau hU_muD hU_mutau
    hQ_ww hQ_pipi hQ_mumu hQ_wpi hQ_wmu hQ_pimu

end V0010Cert

end
