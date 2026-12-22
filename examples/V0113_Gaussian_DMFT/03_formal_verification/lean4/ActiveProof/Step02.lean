import DMFTFoundations

noncomputable section

namespace V0113Cert

open DMFTFoundations

theorem v0113_step02_dirac_embedding_and_td_decomp
    (p : Param3)
    (G : Param3 → ℝ → ℝ)
    (N M B : ℕ)
    (gamma eta_pi sig_pi rho Delta R_act : ℝ)
    (phi : ℕ → Vec)
    (w_R : Vec)
    (s s_next : ℕ)
    (c_pi : ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hM : Real.sqrt (M : ℝ) ≠ 0)
    (hsig : sig_pi ≠ 0)
    (h_cpi : c_pi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) :
    dirac_eval p (fun q => dirac_eval (q.p_pi 0 + q.p_mu 0) (fun y2 => G q y2)) =
        G p (p.p_pi 0 + p.p_mu 0) ∧
    proj_V N phi w_R s + gamma * proj_V N phi p.p_w s_next -
          proj_V N phi p.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - p.p_w j) (phi s) +
            gamma * dot N p.p_w (phi s_next)) ∧
    c_pi * force_pi sig_pi rho Delta R_act =
        eta_pi * rho * Delta * R_act /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination p
      (fun q => q.p_pi 0 + q.p_mu 0) G
  · exact eq03_v0001_td_residual_decomp N gamma phi p.p_w w_R s s_next
  · rw [h_cpi]
    unfold force_pi
    have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hB hM
    have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    field_simp [hBM, hsig, hsig2] <;> ring

end V0113Cert

end
