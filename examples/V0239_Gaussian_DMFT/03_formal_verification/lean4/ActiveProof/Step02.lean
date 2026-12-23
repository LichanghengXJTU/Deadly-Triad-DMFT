import DMFTFoundations

noncomputable section

namespace V0239Cert

open DMFTFoundations

theorem v0239_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma sig_pi rho Delta R_act c_pi c_eta : ℝ)
    (phi psi : ℕ → Vec) (w w_R : Vec) (X : Param4) (s s_next : ℕ) :
    (dirac_eval (proj_V N phi X.p4_w s)
        (fun qw =>
          dirac_eval (proj_V N phi X.p4_pi s)
            (fun qpi => qw + qpi)) =
        proj_V N phi X.p4_w s + proj_V N phi X.p4_pi s) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next))) ∧
    (c_pi * (force_pi sig_pi rho Delta R_act * dot M X.p4_pi (psi s)) =
        (c_pi * (1 / (sig_pi ^ 2))) *
          (rho * Delta * R_act * dot M X.p4_pi (psi s))) ∧
    (c_eta *
        sumN B (fun b =>
          dot M X.p4_mu (psi (b + 1)) +
            gamma * rho * dot M X.p4_aux (psi b) -
            dot M X.p4_aux (psi (b + 1))) =
      c_eta *
        (sumN B (fun b => dot M X.p4_mu (psi (b + 1))) +
          gamma * rho * sumN B (fun b => dot M X.p4_aux (psi b)) -
          sumN B (fun b => dot M X.p4_aux (psi (b + 1))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination
      (proj_V N phi X.p4_w s)
      (fun _ => proj_V N phi X.p4_pi s)
      (fun qw qpi => qw + qpi)
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    simp only [div_eq_mul_inv]
    ring
  · have hsum :
        sumN B (fun b =>
          dot M X.p4_mu (psi (b + 1)) +
            gamma * rho * dot M X.p4_aux (psi b) -
            dot M X.p4_aux (psi (b + 1))) =
          sumN B (fun b => dot M X.p4_mu (psi (b + 1))) +
            gamma * rho * sumN B (fun b => dot M X.p4_aux (psi b)) -
            sumN B (fun b => dot M X.p4_aux (psi (b + 1))) := by
      rw [sumN_minus]
      rw [sumN_plus]
      rw [sumN_scale_l]
    rw [hsum]

end V0239Cert

end
