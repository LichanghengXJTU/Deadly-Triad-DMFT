import DMFTFoundations

noncomputable section

namespace V0097Cert

open DMFTFoundations

theorem v0097_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi rho Delta R_act f_etaS f_etaP i_val eta_f : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R : Vec)
    (Phi : Param4)
    (s s_next : ℕ)
    (Y1 Y2 : Type)
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (f_etaS * force_pi sig_pi rho Delta R_act =
      f_etaS * rho * Delta * R_act * (sig_pi ^ 2)⁻¹) ∧
    ((eta_f * (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹)) *
        (i_val + gamma * rho * f_etaS - f_etaP) =
      eta_f * i_val * (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) +
        eta_f * gamma * rho * f_etaS * (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹) -
        eta_f * f_etaP * (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹)) ∧
    (dot M (fun j => (Phi.p4_pi j + Phi.p4_mu j) + Phi.p4_aux j) (psi s) =
      (dot M Phi.p4_pi (psi s) + dot M Phi.p4_mu (psi s)) +
        dot M Phi.p4_aux (psi s)) ∧
    (dot N (fun j => Phi.p4_w j + w j) (phi s) =
      dot N Phi.p4_w (phi s) + dot N w (phi s)) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · unfold force_pi
    rw [div_eq_mul_inv]
    ring
  constructor
  · ring
  constructor
  · rw [dot_add_l M (fun j => Phi.p4_pi j + Phi.p4_mu j) Phi.p4_aux (psi s)]
    rw [dot_add_l M Phi.p4_pi Phi.p4_mu (psi s)]
  · rw [dot_add_l N Phi.p4_w w (phi s)]

end V0097Cert
