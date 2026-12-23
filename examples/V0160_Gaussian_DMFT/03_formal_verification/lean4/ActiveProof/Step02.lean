import DMFTFoundations

noncomputable section

namespace V0160Cert

open DMFTFoundations

theorem v0160_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma eta_w eta_pi fstar k0 rho Delta R_act phi_val sig_pi : ℝ)
    (phi psi : ℕ → Vec) (P : Param3) (w_R : Vec) (s s_next : ℕ)
    (hBsqrtN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0)
    (hBsqrtM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0)
    (hsig2 : sig_pi ^ 2 ≠ 0) :
    (dirac_eval P.p_w (fun w' =>
      dirac_eval P.p_pi (fun tp =>
        dirac_eval P.p_mu (fun tm =>
          proj_V N phi w' s + proj_V M psi tp s + proj_V M psi tm s_next)))
      = proj_V N phi P.p_w s + proj_V M psi P.p_pi s + proj_V M psi P.p_mu s_next)
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s)
            + gamma * dot N P.p_w (phi s_next)))
    ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (fstar * rho * Delta * phi_val)
      = eta_w * fstar * rho * Delta * phi_val /
          ((B : ℝ) * Real.sqrt (N : ℝ)))
    ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (k0 * force_pi sig_pi rho Delta R_act)
      = eta_pi * k0 * rho * Delta * R_act /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) := by
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  · have h := eq06_dirac_embedding_elimination
        P.p_w (fun _ : Vec => P.p_pi)
        (fun (w' tp : Vec) => dirac_eval P.p_mu (fun tm =>
          proj_V N phi w' s + proj_V M psi tp s + proj_V M psi tm s_next))
    simpa [dirac_eval] using h
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · field_simp [hBsqrtN] <;> ring
  · unfold force_pi
    field_simp [hBsqrtM, hsig2] <;> ring

end V0160Cert
