import DMFTFoundations

noncomputable section

namespace V0011Cert

open DMFTFoundations

theorem v0011_step08_dual_hst_and_langevin_grouping
    (N M : ℕ) (Hdd Hdt Htt uD utau : ℝ)
    (hdet : Hdd * Htt - Hdt ^ 2 ≠ 0)
    (Xn Xnext Xhat Drift zeta : Param3) :
    let detH := Hdd * Htt - Hdt ^ 2;
    Hdd * (Htt / detH) + Hdt * (-Hdt / detH) = 1 ∧
    Hdd * (-Hdt / detH) + Hdt * (Hdd / detH) = 0 ∧
    Hdt * (Htt / detH) + Htt * (-Hdt / detH) = 0 ∧
    Hdt * (-Hdt / detH) + Htt * (Hdd / detH) = 1 ∧
    (uD * (Htt * uD - Hdt * utau) / detH +
        utau * (-Hdt * uD + Hdd * utau) / detH =
      (Htt * uD ^ 2 - 2 * Hdt * uD * utau + Hdd * utau ^ 2) / detH) ∧
    (dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - Xn.p_w j,
          p_pi := fun j => Xnext.p_pi j - Xn.p_pi j,
          p_mu := fun j => Xnext.p_mu j - Xn.p_mu j } -
      dot3 N M Xhat Drift - dot3 N M Xhat zeta =
      dot3 N M Xhat
        { p_w := fun j => Xnext.p_w j - (Xn.p_w j + Drift.p_w j + zeta.p_w j),
          p_pi := fun j => Xnext.p_pi j - (Xn.p_pi j + Drift.p_pi j + zeta.p_pi j),
          p_mu := fun j => Xnext.p_mu j - (Xn.p_mu j + Drift.p_mu j + zeta.p_mu j) }) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hdet]
    ring
  · field_simp [hdet]
    ring
  · field_simp [hdet]
    ring
  · field_simp [hdet]
    ring
  · field_simp [hdet]
    ring
  · exact eq19_post_hst_linear_response_phase_grouping N M Xn Xnext Xhat Drift zeta

end V0011Cert
