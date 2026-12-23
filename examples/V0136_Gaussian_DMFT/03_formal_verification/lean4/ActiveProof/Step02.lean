import DMFTFoundations

noncomputable section

namespace V0136Cert

open DMFTFoundations

theorem v0136_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M : ℕ) (gamma f_eta : ℝ)
    (phi : ℕ → Vec) (p : Param4) (w_R : Vec) (s s_next : ℕ)
    (psi psi_next v : Vec)
    (sig_pi rho delta_val r_act sig_mu xi m_mu m_pi i_state f_eta_next : ℝ) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi p.p4_w s_next -
        proj_V N phi p.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - p.p4_w j) (phi s) +
          gamma * dot N p.p4_w (phi s_next))) ∧
    (dot M (fun j => f_eta * force_pi sig_pi rho delta_val r_act * psi j) v =
      f_eta * rho * delta_val * (1 / sig_pi ^ 2) * r_act * dot M psi v) ∧
    (dot M (fun j => (i_state + gamma * rho * f_eta - f_eta_next) * psi_next j) v =
      (i_state + gamma * rho * f_eta - f_eta_next) * dot M psi_next v) ∧
    (dot M (fun j => p.p4_mu j - p.p4_pi j) psi =
      dot M p.p4_mu psi - dot M p.p4_pi psi) ∧
    ((m_mu + sig_mu * xi) - m_pi = (m_mu - m_pi) + sig_mu * xi) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi p.p4_w w_R s s_next
  · rw [dot_scale_l M (f_eta * force_pi sig_pi rho delta_val r_act) psi v]
    unfold force_pi
    rw [one_div]
    rw [div_eq_mul_inv]
    ring
  · exact dot_scale_l M (i_state + gamma * rho * f_eta - f_eta_next) psi_next v
  · exact dot_sub_l M p.p4_mu p.p4_pi psi
  · ring

end V0136Cert
