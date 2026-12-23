import DMFTFoundations

noncomputable section

namespace V0208Cert

open DMFTFoundations

theorem v0208_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ)
    (hB : 0 < (B : ℝ)) (hN : 0 < (N : ℝ)) (hM : 0 < (M : ℝ))
    (gamma eta_w eta_pi sig_pi : ℝ)
    (hsig : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (Fw Fpi : ℕ → ℝ)
    (kc ka rho Delta R_act psi : ℝ) :
    (dirac_eval t1 (fun y1 =>
       dirac_eval (t2 y1) (fun y2 =>
         dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
       G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
       (Real.sqrt (N : ℝ))⁻¹ *
         (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (dot N (fun j => (kc * rho * Delta) * (phi s) j) w =
       (kc * rho * Delta) * dot N (phi s) w) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * sumN B Fw +
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B Fpi =
      sumN B (fun b =>
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * Fw b +
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * Fpi b)) ∧
    (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) =
       Real.sqrt (B : ℝ) *
         (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) ∧
    (eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)) =
       Real.sqrt (B : ℝ) *
         (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) ∧
    (ka * force_pi sig_pi rho Delta R_act * psi * sig_pi ^ 2 =
       ka * rho * Delta * R_act * psi) := by
  have hsB : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hB)
  have hsN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hN)
  have hsM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hM)
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd := eq06_dirac_embedding_elimination t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
    calc
      dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := hd
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · exact dot_scale_l N (kc * rho * Delta) (phi s) w
  · have hw :
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * sumN B Fw =
        sumN B (fun b => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * Fw b) :=
      (sumN_scale_l B (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) Fw).symm
    have hp :
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B Fpi =
        sumN B (fun b => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * Fpi b) :=
      (sumN_scale_l B (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) Fpi).symm
    calc
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * sumN B Fw +
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * sumN B Fpi
          = sumN B (fun b => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * Fw b) +
            sumN B (fun b => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * Fpi b) := by
              rw [hw, hp]
      _ = sumN B (fun b =>
            (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * Fw b +
            (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * Fpi b) :=
            (sumN_plus B
              (fun b => (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * Fw b)
              (fun b => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * Fpi b)).symm
  · have hBnonnegN : 0 ≤ (B : ℝ) := le_of_lt hB
    have hBsqN : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
      Real.mul_self_sqrt hBnonnegN
    have hden1N : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsB hsN
    have hden2N : Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 :=
      mul_ne_zero hsB hden1N
    have hdenBN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hB) hsN
    calc
      eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
          = eta_w * Real.sqrt (B : ℝ) /
              (Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) := by
                field_simp [hden1N, hden2N]
                ring
      _ = eta_w * Real.sqrt (B : ℝ) /
              ((Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * Real.sqrt (N : ℝ)) := by
                rw [← mul_assoc]
      _ = eta_w * Real.sqrt (B : ℝ) / ((B : ℝ) * Real.sqrt (N : ℝ)) := by
                rw [hBsqN]
      _ = Real.sqrt (B : ℝ) *
              (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) := by
                field_simp [hdenBN]
                ring
  · have hBnonnegM : 0 ≤ (B : ℝ) := le_of_lt hB
    have hBsqM : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
      Real.mul_self_sqrt hBnonnegM
    have hden1M : Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hsB hsM
    have hden2M : Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 :=
      mul_ne_zero hsB hden1M
    have hdenBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero (ne_of_gt hB) hsM
    calc
      eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))
          = eta_pi * Real.sqrt (B : ℝ) /
              (Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))) := by
                field_simp [hden1M, hden2M]
                ring
      _ = eta_pi * Real.sqrt (B : ℝ) /
              ((Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * Real.sqrt (M : ℝ)) := by
                rw [← mul_assoc]
      _ = eta_pi * Real.sqrt (B : ℝ) / ((B : ℝ) * Real.sqrt (M : ℝ)) := by
                rw [hBsqM]
      _ = Real.sqrt (B : ℝ) *
              (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) := by
                field_simp [hdenBM]
                ring
  · have hscal : ka * force_pi sig_pi rho Delta R_act * sig_pi ^ 2 =
        ka * rho * Delta * R_act := by
      unfold force_pi
      field_simp [hsig2]
      ring
    calc
      ka * force_pi sig_pi rho Delta R_act * psi * sig_pi ^ 2
          = (ka * force_pi sig_pi rho Delta R_act * sig_pi ^ 2) * psi := by
              ring
      _ = (ka * rho * Delta * R_act) * psi := by rw [hscal]
      _ = ka * rho * Delta * R_act * psi := by ring

end V0208Cert
