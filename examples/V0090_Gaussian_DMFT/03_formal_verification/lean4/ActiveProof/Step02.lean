import DMFTFoundations

noncomputable section

namespace V0090Cert

open DMFTFoundations

theorem v0090_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (Phi : Param3)
    (N M : ℕ) (gamma : ℝ)
    (phi psi : ℕ → Vec) (w_R : Vec)
    (s s_next t : ℕ)
    (sig_pi rho Delta a m_pi k0 : ℝ) :
    (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi Phi.p_w s_next -
        proj_V N phi Phi.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - Phi.p_w j) (phi s) +
          gamma * dot N Phi.p_w (phi s_next)))
    ∧
    (force_pi sig_pi rho Delta (a - m_pi) =
      (rho * Delta) * ((a - m_pi) / (sig_pi ^ 2)))
    ∧
    (k0 * rho *
        (proj_V N phi w_R s + gamma * proj_V N phi Phi.p_w s_next -
          proj_V N phi Phi.p_w s) =
      k0 * (rho *
        ((Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - Phi.p_w j) (phi s) +
            gamma * dot N Phi.p_w (phi s_next)))))
    ∧
    (sumN M (fun j =>
        force_pi sig_pi rho Delta (a - m_pi) *
          (Phi.p_pi j * psi t j)) =
      force_pi sig_pi rho Delta (a - m_pi) * dot M Phi.p_pi (psi t)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
          dirac_eval (t3 t1 (t2 t1))
            (fun y3 => G t1 (t2 t1) y3) :=
        eq06_dirac_embedding_elimination (Y1 := Y1) (Y2 := Y2)
          t1 t2
          (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi Phi.p_w w_R s s_next
  · unfold force_pi
    ring
  · rw [eq03_v0001_td_residual_decomp N gamma phi Phi.p_w w_R s s_next]
    ring
  · unfold dot
    exact sumN_scale_l M (force_pi sig_pi rho Delta (a - m_pi))
      (fun j => Phi.p_pi j * psi t j)

end V0090Cert
