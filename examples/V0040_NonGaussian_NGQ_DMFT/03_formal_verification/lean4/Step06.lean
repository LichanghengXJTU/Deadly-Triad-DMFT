import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step06_weighted_macro_split
    (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP) (hB : 0 < B) :
    let B_r := (B : ℝ)
    let cw := kw / Real.sqrt B_r
    let cpi := kpi / Real.sqrt B_r
    let cmu := kmu / Real.sqrt B_r
    OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w →
    OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu →
    OP.H_tautau = h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu →
    OP.U_wD = r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w →
    OP.U_wtau = r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu →
    OP.U_piD = r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi →
    OP.U_pitau = r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi →
    OP.U_muD = r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu →
    OP.U_mutau = r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu →
    B_r * OP.Q_ww = sumN B (fun b => Fw b * Fw b) →
    B_r * OP.Q_pipi = sumN B (fun b => Fpi b * Fpi b) →
    B_r * OP.Q_mumu = sumN B (fun b => Fmu b * Fmu b) →
    B_r * OP.Q_wpi = sumN B (fun b => Fw b * Fpi b) →
    B_r * OP.Q_wmu = sumN B (fun b => Fw b * Fmu b) →
    B_r * OP.Q_pimu = sumN B (fun b => Fpi b * Fmu b) →
    S_collective_pair B_r OP L +
      S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP L +
      sumN B (fun b =>
        S_traj_single_exponent cw cpi cmu (yD b) (ytau b) (Fw b) (Fpi b) (Fmu b) OP L) =
      sumN B (fun b =>
        S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma
          cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R X Xhat) := by
  dsimp only
  intro h_H_DD h_H_Dtau h_H_tautau
  intro h_U_wD h_U_wtau h_U_piD h_U_pitau h_U_muD h_U_mutau
  intro h_Q_ww h_Q_pipi h_Q_mumu h_Q_wpi h_Q_wmu h_Q_pimu
  exact eq12_macro_action_three_part_split N M B KB inv_sN inv_sM gamma kw kpi kmu
    w_R X Xhat yD ytau Fw Fpi Fmu OP L hB
    h_H_DD h_H_Dtau h_H_tautau
    h_U_wD h_U_wtau h_U_piD h_U_pitau h_U_muD h_U_mutau
    h_Q_ww h_Q_pipi h_Q_mumu h_Q_wpi h_Q_wmu h_Q_pimu

end V0040Cert
