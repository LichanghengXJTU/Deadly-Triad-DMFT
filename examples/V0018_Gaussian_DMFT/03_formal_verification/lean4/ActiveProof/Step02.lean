import DMFTFoundations

noncomputable section

namespace V0018Cert

open DMFTFoundations

theorem v0018_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi rho Delta R_act eta_w eta_pi Fbar_w : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (Y1 Y2 Y3 : Type*)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    dirac_eval t1
      (fun y1 =>
        dirac_eval (t2 y1)
          (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)) ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next -
        proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next)) ∧
    force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / (sig_pi ^ 2)) ∧
    (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * ((B : ℝ) * Fbar_w) =
      Real.sqrt (B : ℝ) *
        (Real.sqrt (B : ℝ) *
          (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) * Fbar_w ∧
    (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((B : ℝ) * force_pi sig_pi rho Delta R_act) =
      Real.sqrt (B : ℝ) *
        (Real.sqrt (B : ℝ) *
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
        force_pi sig_pi rho Delta R_act := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold dirac_eval
    rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    rw [one_div]
    rw [div_eq_mul_inv]
  · have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hBmul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
      Real.mul_self_sqrt hB0
    calc
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * ((B : ℝ) * Fbar_w)
          = (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * Fbar_w := by
            ring
      _ = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) *
            (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * Fbar_w := by
            rw [hBmul]
      _ = Real.sqrt (B : ℝ) *
            (Real.sqrt (B : ℝ) *
              (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) * Fbar_w := by
            ring
  · have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
    have hBmul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
      Real.mul_self_sqrt hB0
    calc
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((B : ℝ) * force_pi sig_pi rho Delta R_act)
          = (B : ℝ) *
              (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
              force_pi sig_pi rho Delta R_act := by
            ring
      _ = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) *
            (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            force_pi sig_pi rho Delta R_act := by
            rw [hBmul]
      _ = Real.sqrt (B : ℝ) *
            (Real.sqrt (B : ℝ) *
              (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
            force_pi sig_pi rho Delta R_act := by
            ring

end V0018Cert
