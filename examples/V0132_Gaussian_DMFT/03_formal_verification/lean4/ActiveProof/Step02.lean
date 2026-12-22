import DMFTFoundations

noncomputable section

namespace V0132Cert

open DMFTFoundations

theorem v0132_step02_dirac_embedding_and_td_decomp
    (N M : ℕ) (gamma sig_pi : ℝ)
    (phi : ℕ → Vec) (w w_R phi_s psi_s psi_sp : Vec)
    (s s_next : ℕ)
    (X : Param4) (t2 : Param4 → ℕ) (G : Param4 → ℕ → ℝ)
    (bScale cw cpi ceta kw kpi keta : ℝ)
    (hbScale : bScale ≠ 0)
    (hkw : kw = bScale * cw)
    (hkpi : kpi = bScale * cpi)
    (hketa : keta = bScale * ceta)
    (fE fEp rho Delta R : ℝ) :
    (dirac_eval X (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G X (t2 X)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (sumN N (fun j => cw * fE * rho * Delta * phi_s j) +
      sumN M (fun j =>
        cpi * fE * force_pi sig_pi rho Delta R * psi_s j +
        ceta * (gamma * rho * fE - fEp) * psi_sp j) =
      sumN N (fun j => (kw / bScale) * fE * rho * Delta * phi_s j) +
      sumN M (fun j =>
        (kpi / bScale) * fE * force_pi sig_pi rho Delta R * psi_s j +
        (keta / bScale) * (gamma * rho * fE - fEp) * psi_sp j)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination X t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hdw : (bScale * cw) / bScale = cw := by
      field_simp [hbScale] <;> ring
    have hdpi : (bScale * cpi) / bScale = cpi := by
      field_simp [hbScale] <;> ring
    have hdeta : (bScale * ceta) / bScale = ceta := by
      field_simp [hbScale] <;> ring
    have hW :
        sumN N (fun j => cw * fE * rho * Delta * phi_s j) =
          sumN N (fun j => (kw / bScale) * fE * rho * Delta * phi_s j) := by
      apply sumN_ext N
      intro j hj
      simp only [hkw, hdw]
    have hRest :
        sumN M (fun j =>
          cpi * fE * force_pi sig_pi rho Delta R * psi_s j +
          ceta * (gamma * rho * fE - fEp) * psi_sp j) =
        sumN M (fun j =>
          (kpi / bScale) * fE * force_pi sig_pi rho Delta R * psi_s j +
          (keta / bScale) * (gamma * rho * fE - fEp) * psi_sp j) := by
      apply sumN_ext M
      intro j hj
      simp only [hkpi, hketa, hdpi, hdeta]
    rw [hW, hRest]

end V0132Cert

end
