import DMFTFoundations

noncomputable section

namespace V0029Cert

open DMFTFoundations

theorem v0029_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (sig_pi rho Delta R_act : ℝ) (hsig : sig_pi ≠ 0)
    (Bbatch sB sN eta_w : ℝ) (hBsq : Bbatch = sB ^ 2)
    (hsB : sB ≠ 0) (hsN : sN ≠ 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧
    (force_pi sig_pi rho Delta R_act =
      (rho * Delta * R_act) * (1 / sig_pi ^ 2))
    ∧
    (force_pi sig_pi rho Delta R_act * sig_pi ^ 2 = rho * Delta * R_act)
    ∧
    (sB * (eta_w / (Bbatch * sN)) = eta_w / (sB * sN)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
            exact eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
            rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · have hsq : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    unfold force_pi
    field_simp [hsq] <;> ring
  · rw [hBsq]
    field_simp [hsB, hsN] <;> ring

end V0029Cert
