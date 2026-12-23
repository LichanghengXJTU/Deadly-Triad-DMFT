import DMFTFoundations

noncomputable section

namespace V0246Cert

open DMFTFoundations

theorem v0246_step05_grouped_order_parameters
    (N M B : ℕ) (KB : KernelBlocks)
    (cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (kc Gw ka Gpi : ℕ → ℝ) :
    (S_GA_expanded_RHS N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat =
      (-(1 / 2) * yD ^ 2 * h_DD N KB (inv_sN ^ 2) gamma w_R X.p_w
        - yD * ytau * h_Dtau N M KB (inv_sN * inv_sM) gamma w_R X.p_w X.p_pi X.p_mu
        - (1 / 2) * ytau ^ 2 * h_tautau M KB (inv_sM ^ 2) X.p_pi X.p_mu)
      + (-(cw * Fw) * yD * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w
         - (cw * Fw) * ytau * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu
         - (cpi * Fpi) * yD * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi
         - (cpi * Fpi) * ytau * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi
         - (cmu * Fmu) * yD * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu
         - (cmu * Fmu) * ytau * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu)
      + (-(1 / 2) * cw ^ 2 * (Fw * Fw) * blin N N KB.mat_pp Xhat.p_w Xhat.p_w
         - (1 / 2) * cpi ^ 2 * (Fpi * Fpi) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi
         - (1 / 2) * cmu ^ 2 * (Fmu * Fmu) * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu
         - cw * cpi * (Fw * Fpi) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi
         - cw * cmu * (Fw * Fmu) * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu
         - cpi * cmu * (Fpi * Fmu) * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu))
    ∧ (sumN B (fun b => (kc b * Gw b) ^ 2) = sumN B (fun b => kc b ^ 2 * Gw b ^ 2))
    ∧ (sumN B (fun b => (ka b * Gpi b) ^ 2) = sumN B (fun b => ka b ^ 2 * Gpi b ^ 2))
    ∧ (sumN B (fun b => cw * cpi * (kc b * Gw b) * (ka b * Gpi b))
         = cw * cpi * sumN B (fun b => kc b * ka b * Gw b * Gpi b))
    ∧ (sumN B (fun b => cw ^ 2 * (kc b * Gw b) ^ 2
          + 2 * cw * cpi * (kc b * Gw b) * (ka b * Gpi b)
          + cpi ^ 2 * (ka b * Gpi b) ^ 2)
       = sumN B (fun b => cw ^ 2 * (kc b ^ 2 * Gw b ^ 2)
          + 2 * cw * cpi * (kc b * ka b * Gw b * Gpi b)
          + cpi ^ 2 * (ka b ^ 2 * Gpi b ^ 2))) := by
  have hEq := eq11_S_GA_grouped_by_order_parameters
    N M KB cw Fw yD inv_sN gamma cpi Fpi cmu Fmu ytau inv_sM w_R X Xhat
  have hQw :
      sumN B (fun b => (kc b * Gw b) ^ 2) = sumN B (fun b => kc b ^ 2 * Gw b ^ 2) := by
    apply sumN_ext
    intro b hb
    ring
  have hQpi :
      sumN B (fun b => (ka b * Gpi b) ^ 2) = sumN B (fun b => ka b ^ 2 * Gpi b ^ 2) := by
    apply sumN_ext
    intro b hb
    ring
  have hCross :
      sumN B (fun b => cw * cpi * (kc b * Gw b) * (ka b * Gpi b))
        = cw * cpi * sumN B (fun b => kc b * ka b * Gw b * Gpi b) := by
    calc
      sumN B (fun b => cw * cpi * (kc b * Gw b) * (ka b * Gpi b))
          = sumN B (fun b => (cw * cpi) * (kc b * ka b * Gw b * Gpi b)) := by
            apply sumN_ext
            intro b hb
            ring
      _ = (cw * cpi) * sumN B (fun b => kc b * ka b * Gw b * Gpi b) :=
            sumN_scale_l B (cw * cpi) (fun b => kc b * ka b * Gw b * Gpi b)
  have hCombined :
      sumN B (fun b => cw ^ 2 * (kc b * Gw b) ^ 2
          + 2 * cw * cpi * (kc b * Gw b) * (ka b * Gpi b)
          + cpi ^ 2 * (ka b * Gpi b) ^ 2)
        = sumN B (fun b => cw ^ 2 * (kc b ^ 2 * Gw b ^ 2)
          + 2 * cw * cpi * (kc b * ka b * Gw b * Gpi b)
          + cpi ^ 2 * (ka b ^ 2 * Gpi b ^ 2)) := by
    apply sumN_ext
    intro b hb
    ring
  exact ⟨hEq, ⟨hQw, ⟨hQpi, ⟨hCross, hCombined⟩⟩⟩⟩

end V0246Cert
