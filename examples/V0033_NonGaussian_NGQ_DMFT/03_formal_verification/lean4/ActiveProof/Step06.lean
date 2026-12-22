import DMFTFoundations

noncomputable section

namespace V0033Cert

open DMFTFoundations

theorem v0033_ngq_step06_weighted_macro_split
    (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP)
    (hB : 0 < B)
    (h_DD_eq : OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w)
    (h_Dtau_eq : OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu)
    (h_tautau_eq : OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
    (h_U_wD_eq : OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w)
    (h_U_wtau_eq : OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu)
    (h_U_piD_eq : OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi)
    (h_U_pitau_eq : OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi)
    (h_U_muD_eq : OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu)
    (h_U_mutau_eq : OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
    (h_Qww : (B : ℝ) * OP.Q_ww = sumN B (fun b => Fw b * Fw b))
    (h_Qpipi : (B : ℝ) * OP.Q_pipi = sumN B (fun b => Fpi b * Fpi b))
    (h_Qmumu : (B : ℝ) * OP.Q_mumu = sumN B (fun b => Fmu b * Fmu b))
    (h_Qwpi : (B : ℝ) * OP.Q_wpi = sumN B (fun b => Fw b * Fpi b))
    (h_Qwmu : (B : ℝ) * OP.Q_wmu = sumN B (fun b => Fw b * Fmu b))
    (h_Qpimu : (B : ℝ) * OP.Q_pimu = sumN B (fun b => Fpi b * Fmu b)) :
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
          (kw / Real.sqrt (B : ℝ)) (Fw b) (yD b) inv_sN gamma
          (kpi / Real.sqrt (B : ℝ)) (Fpi b)
          (kmu / Real.sqrt (B : ℝ)) (Fmu b) (ytau b) inv_sM
          w_R X Xhat) := by
  exact eq12_macro_action_three_part_split
    N M B KB inv_sN inv_sM gamma kw kpi kmu
    w_R X Xhat yD ytau Fw Fpi Fmu OP L hB
    h_DD_eq h_Dtau_eq h_tautau_eq
    h_U_wD_eq h_U_wtau_eq h_U_piD_eq h_U_pitau_eq h_U_muD_eq h_U_mutau_eq
    h_Qww h_Qpipi h_Qmumu h_Qwpi h_Qwmu h_Qpimu

end V0033Cert
