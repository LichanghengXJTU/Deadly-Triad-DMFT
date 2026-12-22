import DMFTFoundations

noncomputable section

namespace V0061Cert

open DMFTFoundations

def Step06_toParam3 (X4 : Param4) : Param3 :=
  { p_w := X4.p4_w, p_pi := X4.p4_pi, p_mu := X4.p4_mu }

theorem v0061_ngq_step06_weighted_macro_split
    (N M B : ℕ) (KB : KernelBlocks)
    (inv_sN inv_sM gamma kw kpi kmu : ℝ)
    (w_R : Vec) (X4 Xhat4 : Param4)
    (yD ytau Fw Fpi Fmu : ℕ → ℝ)
    (OP : CollectiveOP) (L : ConjugateOP) (hB : 0 < B)
    (hH_DD : OP.H_DD = h_DD N KB (inv_sN ^ 2) gamma w_R (Step06_toParam3 X4).p_w)
    (hH_Dtau : OP.H_Dtau = h_Dtau N M KB (inv_sN * inv_sM) gamma w_R
      (Step06_toParam3 X4).p_w (Step06_toParam3 X4).p_pi (Step06_toParam3 X4).p_mu)
    (hH_tautau : OP.H_tautau = h_tautau M KB (inv_sM ^ 2)
      (Step06_toParam3 X4).p_pi (Step06_toParam3 X4).p_mu)
    (hU_wD : OP.U_wD = r_wD N KB inv_sN gamma w_R
      (Step06_toParam3 X4).p_w (Step06_toParam3 Xhat4).p_w)
    (hU_wtau : OP.U_wtau = r_wtau N M KB inv_sM
      (Step06_toParam3 Xhat4).p_w (Step06_toParam3 X4).p_pi (Step06_toParam3 X4).p_mu)
    (hU_piD : OP.U_piD = r_piD N M KB inv_sN gamma w_R
      (Step06_toParam3 X4).p_w (Step06_toParam3 Xhat4).p_pi)
    (hU_pitau : OP.U_pitau = r_pitau M KB inv_sM
      (Step06_toParam3 X4).p_pi (Step06_toParam3 X4).p_mu (Step06_toParam3 Xhat4).p_pi)
    (hU_muD : OP.U_muD = r_muD N M KB inv_sN gamma w_R
      (Step06_toParam3 X4).p_w (Step06_toParam3 Xhat4).p_mu)
    (hU_mutau : OP.U_mutau = r_mutau M KB inv_sM
      (Step06_toParam3 X4).p_pi (Step06_toParam3 X4).p_mu (Step06_toParam3 Xhat4).p_mu)
    (hQ_ww : (B : ℝ) * OP.Q_ww = sumN B (fun b => Fw b * Fw b))
    (hQ_pipi : (B : ℝ) * OP.Q_pipi = sumN B (fun b => Fpi b * Fpi b))
    (hQ_mumu : (B : ℝ) * OP.Q_mumu = sumN B (fun b => Fmu b * Fmu b))
    (hQ_wpi : (B : ℝ) * OP.Q_wpi = sumN B (fun b => Fw b * Fpi b))
    (hQ_wmu : (B : ℝ) * OP.Q_wmu = sumN B (fun b => Fw b * Fmu b))
    (hQ_pimu : (B : ℝ) * OP.Q_pimu = sumN B (fun b => Fpi b * Fmu b)) :
    let B_r : ℝ := (B : ℝ)
    let cw : ℝ := kw / Real.sqrt B_r
    let cpi : ℝ := kpi / Real.sqrt B_r
    let cmu : ℝ := kmu / Real.sqrt B_r
    S_collective_pair B_r OP L +
        S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R
          (Step06_toParam3 X4) (Step06_toParam3 Xhat4) OP L +
      sumN B (fun b => S_traj_single_exponent cw cpi cmu (yD b) (ytau b)
        (Fw b) (Fpi b) (Fmu b) OP L) =
    sumN B (fun b => S_GA_expanded_RHS N M KB cw (Fw b) (yD b) inv_sN gamma
        cpi (Fpi b) cmu (Fmu b) (ytau b) inv_sM w_R
        (Step06_toParam3 X4) (Step06_toParam3 Xhat4)) := by
  exact eq12_macro_action_three_part_split
    N M B KB inv_sN inv_sM gamma kw kpi kmu w_R
    (Step06_toParam3 X4) (Step06_toParam3 Xhat4)
    yD ytau Fw Fpi Fmu OP L hB
    hH_DD hH_Dtau hH_tautau
    hU_wD hU_wtau hU_piD hU_pitau hU_muD hU_mutau
    hQ_ww hQ_pipi hQ_mumu hQ_wpi hQ_wmu hQ_pimu

end V0061Cert
