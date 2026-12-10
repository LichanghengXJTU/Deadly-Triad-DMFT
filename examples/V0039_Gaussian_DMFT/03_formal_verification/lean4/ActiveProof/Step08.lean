import DMFTFoundations

noncomputable section

namespace V0039Cert

open DMFTFoundations

theorem v0039_step08_dual_hst_and_langevin_grouping
    (N M : ℕ)
    (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift xi_step : Param3)
    (eta_n eta_next eta_hat eta_drift eta_noise : ℝ) :
    (let detH := Hdd * Htt - Hdt ^ 2;
     let aD := (Htt * uD - Hdt * utau) / detH;
     let atau := (-Hdt * uD + Hdd * utau) / detH;
     Hdd * aD + Hdt * atau = uD ∧
     Hdt * aD + Htt * atau = utau ∧
     (-(1 / 2) * (uD * aD + utau * atau) =
       -(1 / (2 * detH)) *
         (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2))) ∧
    (dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j,
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
      + eta_hat * (eta_next - eta_n)
      - (dot3 N M Xhat Drift + eta_hat * eta_drift)
      - (dot3 N M Xhat xi_step + eta_hat * eta_noise) =
     dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }
      + eta_hat * (eta_next - (eta_n + eta_drift + eta_noise))) := by
  constructor
  · dsimp only
    constructor
    · field_simp [hdet]
      ring
    · constructor
      · field_simp [hdet]
        ring
      · have h2 : (2 : ℝ) * (Hdd * Htt - Hdt ^ 2) ≠ 0 := by
          exact mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hdet
        field_simp [hdet, h2]
        ring
  · let Xdif : Param3 :=
      { p_w := fun j => Xnext.p_w j - Xn.p_w j,
        p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
        p_mu := fun j => Xnext.p_mu j - Xn.p_mu j }
    let Xgrp : Param3 :=
      { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + xi_step.p_w j),
        p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + xi_step.p_pi j),
        p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + xi_step.p_mu j) }
    have hgroup :
        dot3 N M Xhat Xdif - dot3 N M Xhat Drift - dot3 N M Xhat xi_step =
          dot3 N M Xhat Xgrp := by
      dsimp [Xdif, Xgrp]
      exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift xi_step
    change
      dot3 N M Xhat Xdif + eta_hat * (eta_next - eta_n)
        - (dot3 N M Xhat Drift + eta_hat * eta_drift)
        - (dot3 N M Xhat xi_step + eta_hat * eta_noise) =
      dot3 N M Xhat Xgrp
        + eta_hat * (eta_next - (eta_n + eta_drift + eta_noise))
    calc
      dot3 N M Xhat Xdif + eta_hat * (eta_next - eta_n)
          - (dot3 N M Xhat Drift + eta_hat * eta_drift)
          - (dot3 N M Xhat xi_step + eta_hat * eta_noise)
          = (dot3 N M Xhat Xdif - dot3 N M Xhat Drift - dot3 N M Xhat xi_step)
              + eta_hat * ((eta_next - eta_n) - eta_drift - eta_noise) := by
            ring
      _ = dot3 N M Xhat Xgrp
              + eta_hat * ((eta_next - eta_n) - eta_drift - eta_noise) := by
            rw [hgroup]
      _ = dot3 N M Xhat Xgrp
              + eta_hat * (eta_next - (eta_n + eta_drift + eta_noise)) := by
            ring

end V0039Cert
end
