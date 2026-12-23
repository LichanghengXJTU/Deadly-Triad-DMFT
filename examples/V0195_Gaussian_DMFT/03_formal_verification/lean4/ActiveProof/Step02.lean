import DMFTFoundations

noncomputable section

namespace V0195Cert

open DMFTFoundations

theorem v0195_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (hNroot : Real.sqrt (N : ℝ) ≠ 0)
    (hMroot : Real.sqrt (M : ℝ) ≠ 0)
    (hB : (B : ℝ) ≠ 0)
    (gamma sig_pi : ℝ) (hsigpi : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (eta_w eta_pi eta_f : ℝ)
    (k_c k_a rho Delta R_act i_now f_now f_next : ℝ)
    (t1 : ℕ) (t2 t3 t4 : ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℕ → ℝ) :
    dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y2) (fun y3 =>
          dirac_eval (t4 y3) (fun y4 => G y1 y2 y3 y4))))
      = G t1 (t2 t1) (t3 (t2 t1)) (t4 (t3 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (k_c * rho * Delta)
      = eta_w * k_c * rho * Delta / ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (k_a * force_pi sig_pi rho Delta R_act)
      = eta_pi * k_a * rho * Delta * R_act /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (i_now + gamma * rho * f_now - f_next)
      = eta_f * (i_now + gamma * rho * f_now - f_next) /
          ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  have hBN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB hNroot
  have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hMroot
  have hsig_sq : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h12 :
        dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y2) (fun y3 =>
              dirac_eval (t4 y3) (fun y4 => G y1 y2 y3 y4))))
        = dirac_eval (t3 (t2 t1)) (fun y3 =>
            dirac_eval (t4 y3) (fun y4 => G t1 (t2 t1) y3 y4)) := by
      simpa using eq06_dirac_embedding_elimination t1 t2
        (fun y1 y2 =>
          dirac_eval (t3 y2) (fun y3 =>
            dirac_eval (t4 y3) (fun y4 => G y1 y2 y3 y4)))
    have h23 :
        dirac_eval (t3 (t2 t1)) (fun y3 =>
          dirac_eval (t4 y3) (fun y4 => G t1 (t2 t1) y3 y4))
        = G t1 (t2 t1) (t3 (t2 t1)) (t4 (t3 (t2 t1))) := by
      simpa using eq06_dirac_embedding_elimination (t3 (t2 t1)) t4
        (fun y3 y4 => G t1 (t2 t1) y3 y4)
    exact h12.trans h23
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · field_simp [hBN] <;> ring
  · unfold force_pi
    field_simp [hBM, hsig_sq] <;> ring
  · field_simp [hBM] <;> ring

end V0195Cert
