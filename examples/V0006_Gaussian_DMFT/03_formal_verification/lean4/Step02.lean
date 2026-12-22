import DMFTFoundations
noncomputable section
namespace V0006Cert
open DMFTFoundations

def Step02_actor_force (k sig_pi rho Delta R_act psi_s : ℝ) : ℝ :=
  k * force_pi sig_pi rho Delta R_act * psi_s

theorem v0006_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N : ℕ) (gamma : ℝ) (phi : ℕ → Vec) (P : Param3) (w_R : Vec)
    (s s_next : ℕ)
    (k_act sig_pi rho Delta R_act psi_s : ℝ) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ * (dot N w_R (phi s) - dot N P.p_w (phi s) +
        gamma * dot N P.p_w (phi s_next))) ∧
    (Step02_actor_force k_act sig_pi rho Delta R_act psi_s =
      k_act * rho * Delta * R_act * (sig_pi ^ 2)⁻¹ * psi_s) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · have htd := eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
    rw [htd, dot_sub_l N w_R P.p_w (phi s)]
  · rw [Step02_actor_force, force_pi, div_eq_mul_inv]
    ring

end V0006Cert
