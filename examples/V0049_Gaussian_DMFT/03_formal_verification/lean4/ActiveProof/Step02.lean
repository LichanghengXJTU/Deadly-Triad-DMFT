import DMFTFoundations

noncomputable section

namespace V0049Cert

open DMFTFoundations

theorem v0049_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (x1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (gamma sig_pi : ℝ)
    (phi psi : ℕ → Vec)
    (P : Param3) (w_R : Vec)
    (s s_next : ℕ)
    (kc ka rho Delta R_act : ℝ) :
    (dirac_eval x1 (fun y1 =>
       dirac_eval (t2 y1) (fun y2 =>
         dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G x1 (t2 x1) (t3 x1 (t2 x1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
       (Real.sqrt (N : ℝ))⁻¹ *
         (dot N (fun j => w_R j - P.p_w j) (phi s) + gamma * dot N P.p_w (phi s_next)))
    ∧
    (proj_V M psi P.p_mu s - proj_V M psi P.p_pi s =
       (Real.sqrt (M : ℝ))⁻¹ *
         dot M (fun j => P.p_mu j - P.p_pi j) (psi s))
    ∧
    ((kc * force_pi sig_pi rho Delta R_act) * dot N (phi s) (phi s_next)
       = kc * ((rho * Delta * R_act / (sig_pi ^ 2)) *
           dot N (phi s) (phi s_next))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval x1 (fun y1 =>
         dirac_eval (t2 y1) (fun y2 =>
           dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
        = dirac_eval (t3 x1 (t2 x1)) (fun y3 => G x1 (t2 x1) y3) :=
        eq06_dirac_embedding_elimination x1 t2
          (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G x1 (t2 x1) (t3 x1 (t2 x1)) := rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · unfold proj_V
    rw [dot_sub_l M P.p_mu P.p_pi (psi s)]
    exact (mul_sub (Real.sqrt (M : ℝ))⁻¹
      (dot M P.p_mu (psi s)) (dot M P.p_pi (psi s))).symm
  · unfold force_pi
    exact mul_assoc kc (rho * Delta * R_act / (sig_pi ^ 2))
      (dot N (phi s) (phi s_next))

end V0049Cert
