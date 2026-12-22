import DMFTFoundations

noncomputable section

namespace V0062Cert

open DMFTFoundations

theorem v0062_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi : ℝ) (hsig : sig_pi ≠ 0)
    (etaw etapi etaf rho feta Delta iSrc fetaP : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (phiS psiPi psiP : ℕ → ℝ) (Rvec : ℕ → ℝ) (R_act : ℝ)
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((sig_pi ^ 2) * force_pi sig_pi rho Delta R_act = rho * Delta * R_act) ∧
    (sumN B (fun b =>
      (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * feta * Delta * phiS b) -
      (etaw / (B : ℝ)) * rho * feta * Delta * (phiS b / Real.sqrt (N : ℝ))) = 0) ∧
    (sumN B (fun b =>
      (etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (rho * Delta * Rvec b / sig_pi ^ 2) * psiPi b -
      (etapi / (B : ℝ)) * rho * Delta * (Rvec b / sig_pi ^ 2) *
          (psiPi b / Real.sqrt (M : ℝ))) = 0) ∧
    (sumN B (fun b =>
      (etaf / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (iSrc + gamma * rho * feta - fetaP) * psiP b -
      (etaf / (B : ℝ)) * (iSrc + gamma * rho * feta - fetaP) *
          (psiP b / Real.sqrt (M : ℝ))) = 0) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hSN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hSM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · unfold force_pi
        field_simp [hsig2] <;> ring
      · constructor
        · calc
            sumN B (fun b =>
              (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * feta * Delta * phiS b) -
              (etaw / (B : ℝ)) * rho * feta * Delta *
                (phiS b / Real.sqrt (N : ℝ))) =
                sumN B (fun _ : ℕ => (0 : ℝ)) := by
              apply sumN_ext
              intro i _
              field_simp [hBne, hSN] <;> ring
            _ = 0 := sumN_zero B
        · constructor
          · calc
              sumN B (fun b =>
                (etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
                    (rho * Delta * Rvec b / sig_pi ^ 2) * psiPi b -
                (etapi / (B : ℝ)) * rho * Delta * (Rvec b / sig_pi ^ 2) *
                    (psiPi b / Real.sqrt (M : ℝ))) =
                  sumN B (fun _ : ℕ => (0 : ℝ)) := by
                apply sumN_ext
                intro i _
                field_simp [hBne, hSM, hsig2] <;> ring
              _ = 0 := sumN_zero B
          · calc
              sumN B (fun b =>
                (etaf / ((B : ℝ) * Real.sqrt (M : ℝ))) *
                    (iSrc + gamma * rho * feta - fetaP) * psiP b -
                (etaf / (B : ℝ)) * (iSrc + gamma * rho * feta - fetaP) *
                    (psiP b / Real.sqrt (M : ℝ))) =
                  sumN B (fun _ : ℕ => (0 : ℝ)) := by
                apply sumN_ext
                intro i _
                field_simp [hBne, hSM] <;> ring
              _ = 0 := sumN_zero B

end V0062Cert
