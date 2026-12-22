import DMFTFoundations

noncomputable section

namespace V0026Cert

open DMFTFoundations

theorem v0026_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi kc f_eta_s f_eta_sp i_field rho Delta R_act : ℝ)
    (etaw etapi etaf : ℝ)
    (phi psi : ℕ → Vec)
    (s s_next : ℕ)
    (P0 P1 : Param4)
    (Q : Vec → Vec → Vec → Vec → ℝ) :
    (dirac_eval P0.p4_w
      (fun w' =>
        dirac_eval P0.p4_pi
          (fun pi' =>
            dirac_eval P0.p4_mu
              (fun mu' =>
                dirac_eval P0.p4_aux
                  (fun eta' => Q w' pi' mu' eta')))) =
      Q P0.p4_w P0.p4_pi P0.p4_mu P0.p4_aux) ∧
    (proj_V N phi P1.p4_w s +
        gamma * proj_V N phi P0.p4_w s_next -
        proj_V N phi P0.p4_w s =
      (dot N (fun j => P1.p4_w j - P0.p4_w j) (phi s) +
          gamma * dot N P0.p4_w (phi s_next)) /
        Real.sqrt (N : ℝ)) ∧
    ((etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (kc * rho * Delta * phi s 0) +
        (etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          force_pi sig_pi rho Delta R_act +
        (etaf / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((i_field + gamma * rho * f_eta_s - f_eta_sp) * psi s_next 0) =
      etaw * (kc * rho * Delta * phi s 0) /
          ((B : ℝ) * Real.sqrt (N : ℝ)) +
        etapi * (rho * Delta * R_act / (sig_pi ^ 2)) /
          ((B : ℝ) * Real.sqrt (M : ℝ)) +
        etaf * ((i_field + gamma * rho * f_eta_s - f_eta_sp) * psi s_next 0) /
          ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  constructor
  · exact rfl
  constructor
  · have h := eq03_v0001_td_residual_decomp N gamma phi P0.p4_w P1.p4_w s s_next
    rw [h]
    ring
  · unfold force_pi
    ring

end V0026Cert
