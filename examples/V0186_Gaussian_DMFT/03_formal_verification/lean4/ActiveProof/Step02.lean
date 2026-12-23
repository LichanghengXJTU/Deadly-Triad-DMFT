import DMFTFoundations
noncomputable section
namespace V0186Cert
open DMFTFoundations

theorem v0186_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*} (t1 : Y1) (t2 : Y1 → Y2)
    (t3 : Y1 → Y2 → Y3) (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (gamma rho Delta R_act sig_pi : ℝ)
    (P : Param3) (phi : ℕ → Vec) (w_R : Vec) (s s_next : ℕ) :
    (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p_w j) (phi s) +
          gamma * dot N P.p_w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act =
      (rho * Delta * R_act) * (1 / (sig_pi ^ 2))) := by
  constructor
  · rw [eq06_dirac_embedding_elimination]
    rfl
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
    · simp [force_pi, div_eq_mul_inv, one_div]

end V0186Cert
end
