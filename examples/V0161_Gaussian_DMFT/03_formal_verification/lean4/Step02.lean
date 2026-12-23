import DMFTFoundations

noncomputable section

namespace V0161Cert

open DMFTFoundations

theorem v0161_step02_dirac_embedding_and_td_decomp
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N B : ℕ) (gamma c_w : ℝ) (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ) (F_w : ℕ → ℝ)
    (sig_pi rho Delta R_act : ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (sumN B (fun b => c_w * F_w b) = c_w * sumN B F_w) ∧
    (force_pi sig_pi rho Delta R_act = (1 / sig_pi ^ 2) * (rho * Delta * R_act)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · exact sumN_scale_l B c_w F_w
  · unfold force_pi
    rw [div_eq_mul_inv]
    ring

end V0161Cert
