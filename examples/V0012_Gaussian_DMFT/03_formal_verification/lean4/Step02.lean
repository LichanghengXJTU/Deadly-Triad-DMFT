import DMFTFoundations

noncomputable section

namespace V0012Cert

open DMFTFoundations

theorem v0012_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (P : Param4)
    (phi : ℕ → Vec) (w_R : Vec)
    (y_w : Vec) (next_pi : Vec → Vec)
    (next_mu : Vec → Vec → Vec) (next_eta : Vec → Vec → Vec → Vec)
    (G : Vec → Vec → Vec → Vec → ℝ)
    (gamma sig_pi sig_mu eta_w eta_pi eta_f k_c k_a rho Delta R tau xi : ℝ)
    (phi_s psi_s psi_sp iS feta fetap : ℝ)
    (s s_next : ℕ)
    (hN : (0 : ℝ) < (N : ℝ))
    (hM : (0 : ℝ) < (M : ℝ))
    (hB : (0 : ℝ) < (B : ℝ))
    (hsig : sig_pi ≠ 0)
    (hR : R = tau + sig_mu * xi) :
    (dirac_eval y_w (fun y1 =>
        dirac_eval (next_pi y1) (fun y2 =>
          dirac_eval (next_mu y1 y2) (fun y3 =>
            dirac_eval (next_eta y1 y2 y3) (fun y4 => G y1 y2 y3 y4)))) =
      G y_w (next_pi y_w) (next_mu y_w (next_pi y_w))
        (next_eta y_w (next_pi y_w) (next_mu y_w (next_pi y_w))))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next
        - proj_V N phi P.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p4_w j) (phi s)
          + gamma * dot N P.p4_w (phi s_next)))
    ∧
    (R - tau = sig_mu * xi)
    ∧
    (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) * (k_c * rho * Delta * phi_s)
      + eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)) *
          (k_a * force_pi sig_pi rho Delta R * psi_s)
      + eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)) *
          ((iS + gamma * rho * feta - fetap) * psi_sp) =
      eta_w * k_c * rho * Delta * phi_s /
          ((B : ℝ) * Real.sqrt (N : ℝ))
      + eta_pi * k_a * rho * Delta * R * psi_s /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)
      + eta_f * (iS + gamma * rho * feta - fetap) * psi_sp /
          ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval y_w (fun y1 =>
          dirac_eval (next_pi y1) (fun y2 =>
            dirac_eval (next_mu y1 y2) (fun y3 =>
              dirac_eval (next_eta y1 y2 y3) (fun y4 => G y1 y2 y3 y4))))
        = dirac_eval (next_mu y_w (next_pi y_w)) (fun y3 =>
            dirac_eval (next_eta y_w (next_pi y_w) y3) (fun y4 =>
              G y_w (next_pi y_w) y3 y4)) := by
          exact eq06_dirac_embedding_elimination y_w next_pi
            (fun y1 y2 =>
              dirac_eval (next_mu y1 y2) (fun y3 =>
                dirac_eval (next_eta y1 y2 y3) (fun y4 =>
                  G y1 y2 y3 y4)))
      _ = G y_w (next_pi y_w) (next_mu y_w (next_pi y_w))
            (next_eta y_w (next_pi y_w) (next_mu y_w (next_pi y_w))) := by
          exact eq06_dirac_embedding_elimination
            (next_mu y_w (next_pi y_w))
            (fun y3 => next_eta y_w (next_pi y_w) y3)
            (fun y3 y4 => G y_w (next_pi y_w) y3 y4)
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s s_next
  · rw [hR]
    ring
  · unfold force_pi
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

end V0012Cert

end
