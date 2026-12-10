import DMFTFoundations

noncomputable section

namespace V0010Cert

open DMFTFoundations

theorem v0010_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma cw cpi cmu kw kpi kmu Fw1 Fw2 Fmu : ℝ)
    (kzero rho1 Deltab1 tauval sigmu xi1 psi1 sigpi : ℝ)
    (hB : Real.sqrt (B : ℝ) ≠ 0)
    (hsig2 : sigpi ^ 2 ≠ 0)
    (hden : Real.sqrt (B : ℝ) * sigpi ^ 2 ≠ 0)
    (hkw : kw = Real.sqrt (B : ℝ) * cw)
    (hkpi : kpi = Real.sqrt (B : ℝ) * cpi)
    (hkmu : kmu = Real.sqrt (B : ℝ) * cmu)
    (t1 : ℕ) (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (i_sp f_s f_sp rho : ℝ) :
    ((dirac_eval t1
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
      (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))) ∧
    ((cw * (Fw1 + Fw2) +
          cpi * (kzero * rho1 * Deltab1 * (tauval + sigmu * xi1) * psi1 / sigpi ^ 2) +
          cmu * Fmu =
        kw * (Fw1 + Fw2) / Real.sqrt (B : ℝ) +
          kpi * kzero * rho1 * Deltab1 * tauval * psi1 /
            (Real.sqrt (B : ℝ) * sigpi ^ 2) +
          kpi * kzero * rho1 * Deltab1 * sigmu * xi1 * psi1 /
            (Real.sqrt (B : ℝ) * sigpi ^ 2) +
          kmu * Fmu / Real.sqrt (B : ℝ)) ∧
      (i_sp + gamma * rho * f_s - f_sp =
        (i_sp - f_sp) + gamma * rho * f_s)) := by
  have hdirac :
      dirac_eval t1
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        G t1 (t2 t1) (t3 t1 (t2 t1)) := by
    calc
      dirac_eval t1
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1))
              (fun y3 => G t1 (t2 t1) y3) := by
            exact eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ) t1 t2
              (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := rfl
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hFw :
      cw * (Fw1 + Fw2) = kw * (Fw1 + Fw2) / Real.sqrt (B : ℝ) := by
    rw [hkw]
    field_simp [hB] <;> ring
  have hPi :
      cpi * (kzero * rho1 * Deltab1 * (tauval + sigmu * xi1) * psi1 / sigpi ^ 2) =
        kpi * kzero * rho1 * Deltab1 * tauval * psi1 /
            (Real.sqrt (B : ℝ) * sigpi ^ 2) +
          kpi * kzero * rho1 * Deltab1 * sigmu * xi1 * psi1 /
            (Real.sqrt (B : ℝ) * sigpi ^ 2) := by
    rw [hkpi]
    field_simp [hB, hsig2, hden] <;> ring
  have hMu :
      cmu * Fmu = kmu * Fmu / Real.sqrt (B : ℝ) := by
    rw [hkmu]
    field_simp [hB] <;> ring
  have hforce :
      cw * (Fw1 + Fw2) +
          cpi * (kzero * rho1 * Deltab1 * (tauval + sigmu * xi1) * psi1 / sigpi ^ 2) +
          cmu * Fmu =
        kw * (Fw1 + Fw2) / Real.sqrt (B : ℝ) +
          kpi * kzero * rho1 * Deltab1 * tauval * psi1 /
            (Real.sqrt (B : ℝ) * sigpi ^ 2) +
          kpi * kzero * rho1 * Deltab1 * sigmu * xi1 * psi1 /
            (Real.sqrt (B : ℝ) * sigpi ^ 2) +
          kmu * Fmu / Real.sqrt (B : ℝ) := by
    rw [hFw, hPi, hMu]
    ring
  have hemph :
      i_sp + gamma * rho * f_s - f_sp =
        (i_sp - f_sp) + gamma * rho * f_s := by
    ring
  exact ⟨⟨hdirac, htd⟩, ⟨hforce, hemph⟩⟩

end V0010Cert
