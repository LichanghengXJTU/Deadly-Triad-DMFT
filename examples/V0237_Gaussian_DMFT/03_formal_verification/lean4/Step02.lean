import DMFTFoundations

noncomputable section

namespace V0237Cert

open DMFTFoundations

theorem v0237_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ) (sB : ℝ) (hsB : sB ≠ 0)
    (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (sig_pi rho Delta R_act fstar : ℝ) (hsig : sig_pi ≠ 0)
    (Fw Fpi Feta : ℝ)
    (cw cpi ceta kw kpi keta : ℝ)
    (hkw : kw = sB * cw)
    (hkpi : kpi = sB * cpi)
    (hketa : keta = sB * ceta) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)
    ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))
    ∧
    (cw * Fw + cpi * Fpi + ceta * Feta =
      (kw / sB) * Fw + (kpi / sB) * Fpi + (keta / sB) * Feta)
    ∧
    (fstar * force_pi sig_pi rho Delta R_act) * (sig_pi ^ 2) =
      fstar * rho * Delta * R_act := by
  have hcw : kw / sB = cw := by
    rw [hkw]
    field_simp [hsB]
  have hcpi : kpi / sB = cpi := by
    rw [hkpi]
    field_simp [hsB]
  have hceta : keta / sB = ceta := by
    rw [hketa]
    field_simp [hsB]
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  have hforce :
      (fstar * force_pi sig_pi rho Delta R_act) * (sig_pi ^ 2) =
        fstar * rho * Delta * R_act := by
    unfold force_pi
    field_simp [hsig2]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · rw [← hcw, ← hcpi, ← hceta]
  · exact hforce

end V0237Cert
