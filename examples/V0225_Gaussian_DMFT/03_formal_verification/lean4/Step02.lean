import DMFTFoundations

noncomputable section

namespace V0225Cert

open DMFTFoundations

theorem v0225_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : (0 : ℝ) < (N : ℝ)) (hM : (0 : ℝ) < (M : ℝ)) (hB : (0 : ℝ) < (B : ℝ))
    (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t1 : ℝ) (t2 : ℝ → ℝ) (G : ℝ → ℝ → ℝ)
    (sig_pi rho Delta R_act eta_w eta_pi fc phiw psiw : ℝ)
    (cw cpi kw : ℝ)
    (hcw : cw = eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
    (hcpi : cpi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (hkw : kw = Real.sqrt (B : ℝ) * cw) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (((eta_w / Real.sqrt (N : ℝ)) * (fc * rho * Delta * phiw)
        - Real.sqrt (B : ℝ) * kw * (fc * rho * Delta * phiw))
      + ((eta_pi / Real.sqrt (M : ℝ)) * (force_pi sig_pi rho Delta R_act * psiw)
        - (B : ℝ) * cpi * (force_pi sig_pi rho Delta R_act * psiw)) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hN
    have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hM
    have hBnonneg : (0 : ℝ) ≤ (B : ℝ) := le_of_lt hB
    have hNsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNnonneg
    have hMsq : Real.sqrt (M : ℝ) ^ 2 = (M : ℝ) := Real.sq_sqrt hMnonneg
    have hBmul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
      Real.mul_self_sqrt hBnonneg
    have hsqrtN_ne : Real.sqrt (N : ℝ) ≠ 0 := by
      intro hz
      have hzero : (N : ℝ) = 0 := by
        rw [← hNsq, hz]
        norm_num
      linarith
    have hsqrtM_ne : Real.sqrt (M : ℝ) ≠ 0 := by
      intro hz
      have hzero : (M : ℝ) = 0 := by
        rw [← hMsq, hz]
        norm_num
      linarith
    have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB
    set Cw : ℝ := fc * rho * Delta * phiw
    set Cp : ℝ := force_pi sig_pi rho Delta R_act * psiw
    have hmulW : Real.sqrt (B : ℝ) *
        (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) =
        eta_w / Real.sqrt (N : ℝ) := by
      calc
        Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))))
            = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) *
                (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) := by ring
        _ = (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) := by rw [hBmul]
        _ = eta_w / Real.sqrt (N : ℝ) := by
              field_simp [hB_ne, hsqrtN_ne] <;> ring
    have hmulP : (B : ℝ) *
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) =
        eta_pi / Real.sqrt (M : ℝ) := by
      field_simp [hB_ne, hsqrtM_ne] <;> ring
    have hW : (eta_w / Real.sqrt (N : ℝ)) * Cw -
        Real.sqrt (B : ℝ) * kw * Cw = 0 := by
      calc
        (eta_w / Real.sqrt (N : ℝ)) * Cw - Real.sqrt (B : ℝ) * kw * Cw
            = (eta_w / Real.sqrt (N : ℝ)) * Cw -
                (Real.sqrt (B : ℝ) *
                  (Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))))) * Cw := by
              rw [hkw, hcw]
        _ = (eta_w / Real.sqrt (N : ℝ)) * Cw -
                (eta_w / Real.sqrt (N : ℝ)) * Cw := by rw [hmulW]
        _ = 0 := by ring
    have hP : (eta_pi / Real.sqrt (M : ℝ)) * Cp -
        (B : ℝ) * cpi * Cp = 0 := by
      calc
        (eta_pi / Real.sqrt (M : ℝ)) * Cp - (B : ℝ) * cpi * Cp
            = (eta_pi / Real.sqrt (M : ℝ)) * Cp -
                ((B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) * Cp := by
              rw [hcpi]
        _ = (eta_pi / Real.sqrt (M : ℝ)) * Cp -
                (eta_pi / Real.sqrt (M : ℝ)) * Cp := by rw [hmulP]
        _ = 0 := by ring
    calc
      (eta_w / Real.sqrt (N : ℝ)) * Cw - Real.sqrt (B : ℝ) * kw * Cw +
          ((eta_pi / Real.sqrt (M : ℝ)) * Cp - (B : ℝ) * cpi * Cp)
          = ((eta_w / Real.sqrt (N : ℝ)) * Cw - Real.sqrt (B : ℝ) * kw * Cw) +
              ((eta_pi / Real.sqrt (M : ℝ)) * Cp - (B : ℝ) * cpi * Cp) := by ring
      _ = 0 + 0 := by rw [hW, hP]
      _ = 0 := by ring

end V0225Cert
