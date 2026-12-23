import DMFTFoundations

noncomputable section

namespace V0149Cert

open DMFTFoundations

theorem v0149_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi sig_mu eta_w eta_pi rho phis psistar Delta xi a_act tau R_act
      F_w F_pi c_w c_pi k_w : ℝ)
    (phi : ℕ → Vec) (psi : Vec) (w w_R theta_pi theta_mu : Vec)
    (s s_next : ℕ)
    (Y1 Y2 Y3 : Type)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y2 → Y3)
    (G : Y2 → Y3 → ℝ)
    (hF_w : F_w = rho * Delta * phis)
    (hF_pi : F_pi = force_pi sig_pi rho Delta (R_act * psistar))
    (hc_w : c_w = eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
    (hc_pi : c_pi = eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
    (hk_w : k_w = Real.sqrt (B : ℝ) * c_w)
    (hB : (B : ℝ) ≠ 0)
    (hsqrtB : Real.sqrt (B : ℝ) ≠ 0)
    (hsqrtM : Real.sqrt (M : ℝ) ≠ 0)
    (hsig : sig_pi ≠ 0)
    (htau : tau =
      proj_V M (fun _ => psi) theta_mu s -
        proj_V M (fun _ => psi) theta_pi s)
    (ha_act : a_act =
      proj_V M (fun _ => psi) theta_mu s + sig_mu * xi)
    (hR_act : R_act = a_act - proj_V M (fun _ => psi) theta_pi s) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y2) (fun y3 => G y2 y3))) =
      G (t2 t1) (t3 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
        proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (R_act = tau + sig_mu * xi) ∧
    (k_w = Real.sqrt (B : ℝ) *
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) ∧
    (F_w = rho * Delta * phis) ∧
    (k_w * (F_w / Real.sqrt (B : ℝ)) + c_pi * F_pi - c_w * F_w -
      eta_pi * rho * Delta * R_act * psistar /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) = 0) := by
  have h_dirac :
      dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y2) (fun y3 => G y2 y3))) =
      G (t2 t1) (t3 (t2 t1)) := by
    calc
      dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y2) (fun y3 => G y2 y3)))
          = dirac_eval (t3 (t2 t1)) (fun y3 => G (t2 t1) y3) := by
              exact eq06_dirac_embedding_elimination t1 t2
                (fun _ y2 =>
                  dirac_eval (t3 y2) (fun y3 => G y2 y3))
      _ = G (t2 t1) (t3 (t2 t1)) := rfl

  have h_td :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next -
          proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)) :=
    eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next

  have h_res : R_act = tau + sig_mu * xi := by
    rw [hR_act, ha_act, htau]
    ring

  have h_kw_scaled :
      k_w = Real.sqrt (B : ℝ) *
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) :=
    hk_w.trans (congrArg
      (fun x : ℝ => Real.sqrt (B : ℝ) * x) hc_w)

  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig

  have h_cancel :
      k_w * (F_w / Real.sqrt (B : ℝ)) = c_w * F_w := by
    rw [hk_w]
    field_simp [hsqrtB] <;> ring

  have h_actor :
      c_pi * F_pi =
        eta_pi * rho * Delta * R_act * psistar /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
    rw [hc_pi, hF_pi]
    unfold force_pi
    field_simp [hB, hsqrtM, hsig2] <;> ring

  have h_force :
      k_w * (F_w / Real.sqrt (B : ℝ)) + c_pi * F_pi - c_w * F_w -
        eta_pi * rho * Delta * R_act * psistar /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) = 0 := by
    rw [h_cancel, h_actor]
    ring

  exact ⟨h_dirac, h_td, h_res, h_kw_scaled, hF_w, h_force⟩

end V0149Cert
