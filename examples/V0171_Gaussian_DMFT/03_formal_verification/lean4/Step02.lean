import DMFTFoundations

noncomputable section

namespace V0171Cert

open DMFTFoundations

def Step02_cw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (B M : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_ceta (B M : ℕ) (eta_f : ℝ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_Fw (B N : ℕ) (eta_w kc rho Delta phi_s : ℝ) : ℝ :=
  Step02_cw B N eta_w * (kc * rho * Delta * phi_s)

def Step02_Fpi (B M : ℕ) (sig_pi eta_pi ka rho Delta R_act psi_s : ℝ) : ℝ :=
  Step02_cpi B M eta_pi * ka * force_pi sig_pi rho Delta R_act * psi_s

def Step02_Feta (B M : ℕ) (eta_f gamma i_on rho f_s f_sp psi_sp : ℝ) : ℝ :=
  Step02_ceta B M eta_f * ((i_on + gamma * rho * f_s - f_sp) * psi_sp)

def Step02_feta (M : ℕ) (eta psi : Vec) : ℝ :=
  1 + dot M eta psi / Real.sqrt (M : ℝ)

theorem v0171_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hB : 0 < B)
    (gamma sig_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (eta_w eta_pi eta_f eta_mu theta_pi theta_mu i0 rho0 : ℝ)
    (kc ka rho Delta R_act phi_amp psi_amp psi_sp_amp i_amp f_s f_sp : ℕ → ℝ)
    (eta_vec psi_vec_s psi_vec_sp : Vec)
    (tdelta : ℝ)
    (t2 : ℝ → ℝ) (t3 : ℝ → ℝ → ℝ) (t4 : ℝ → ℝ → ℝ → ℝ)
    (G : ℝ → ℝ → ℝ → ℝ → ℝ) :
    (dirac_eval tdelta (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 =>
            dirac_eval (t4 y1 y2 y3) (fun y4 => G y1 y2 y3 y4))))
      = G tdelta (t2 tdelta)
          (t3 tdelta (t2 tdelta))
          (t4 tdelta (t2 tdelta) (t3 tdelta (t2 tdelta))))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧ (eta_mu * (theta_pi - theta_mu) +
          sumN B (fun b =>
            Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b)
            + Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b)
            + Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b))
        = eta_mu * (theta_pi - theta_mu)
          + Step02_cw B N eta_w *
              sumN B (fun b => kc b * rho b * Delta b * phi_amp b)
          + (Step02_cpi B M eta_pi / sig_pi ^ 2) *
              sumN B (fun b => ka b * rho b * Delta b * R_act b * psi_amp b)
          + Step02_ceta B M eta_f *
              sumN B (fun b =>
                (i_amp b + gamma * rho b * f_s b - f_sp b) * psi_sp_amp b))
    ∧ (Real.sqrt (B : ℝ) * Step02_cw B N eta_w
        = eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)))
    ∧ (i0 + gamma * rho0 * Step02_feta M eta_vec psi_vec_s
          - Step02_feta M eta_vec psi_vec_sp
        = (i0 - 1) + gamma * rho0
          + gamma * rho0 * (dot M eta_vec psi_vec_s / Real.sqrt (M : ℝ))
          - dot M eta_vec psi_vec_sp / Real.sqrt (M : ℝ)) := by
  refine ⟨?_, ?_⟩
  · simp [dirac_eval]
  · refine ⟨?_, ?_⟩
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · refine ⟨?_, ?_⟩
      · have hsplit :
            sumN B (fun b =>
                Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b)
                + Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b)
                + Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b))
              = sumN B (fun b =>
                  Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b))
                + sumN B (fun b =>
                  Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b))
                + sumN B (fun b =>
                  Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b)) := by
          calc
            sumN B (fun b =>
                Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b)
                + Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b)
                + Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b))
                = sumN B (fun b =>
                  (Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b)
                    + Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b))
                  + Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b)) := by
                  rfl
            _ = sumN B (fun b =>
                  Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b)
                  + Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b))
                + sumN B (fun b =>
                  Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b)) := by
                  rw [sumN_plus B
                    (fun b =>
                      Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b)
                      + Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b))
                    (fun b =>
                      Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b))]
            _ = (sumN B (fun b =>
                    Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b))
                  + sumN B (fun b =>
                    Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b)))
                + sumN B (fun b =>
                  Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b)) := by
                  rw [sumN_plus B
                    (fun b =>
                      Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b))
                    (fun b =>
                      Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b))]
        have hfw :
            sumN B (fun b =>
                Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b))
              = Step02_cw B N eta_w *
                  sumN B (fun b => kc b * rho b * Delta b * phi_amp b) := by
          simpa [Step02_Fw] using
            (sumN_scale_l B (Step02_cw B N eta_w)
              (fun b => kc b * rho b * Delta b * phi_amp b))
        have hfpi :
            sumN B (fun b =>
                Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b))
              = (Step02_cpi B M eta_pi / sig_pi ^ 2) *
                  sumN B (fun b => ka b * rho b * Delta b * R_act b * psi_amp b) := by
          rw [← sumN_scale_l B (Step02_cpi B M eta_pi / sig_pi ^ 2)
            (fun b => ka b * rho b * Delta b * R_act b * psi_amp b)]
          refine sumN_ext B _ _ ?_
          intro b hb
          unfold Step02_Fpi Step02_cpi force_pi
          ring
        have hfeta :
            sumN B (fun b =>
                Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b))
              = Step02_ceta B M eta_f *
                  sumN B (fun b =>
                    (i_amp b + gamma * rho b * f_s b - f_sp b) * psi_sp_amp b) := by
          simpa [Step02_Feta] using
            (sumN_scale_l B (Step02_ceta B M eta_f)
              (fun b =>
                (i_amp b + gamma * rho b * f_s b - f_sp b) * psi_sp_amp b))
        calc
          eta_mu * (theta_pi - theta_mu) +
              sumN B (fun b =>
                Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b)
                + Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b)
                + Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b))
            = eta_mu * (theta_pi - theta_mu) +
                (sumN B (fun b =>
                    Step02_Fw B N eta_w (kc b) (rho b) (Delta b) (phi_amp b))
                  + sumN B (fun b =>
                    Step02_Fpi B M sig_pi eta_pi (ka b) (rho b) (Delta b) (R_act b) (psi_amp b))
                  + sumN B (fun b =>
                    Step02_Feta B M eta_f gamma (i_amp b) (rho b) (f_s b) (f_sp b) (psi_sp_amp b))) := by
              rw [hsplit]
          _ = eta_mu * (theta_pi - theta_mu) +
                (Step02_cw B N eta_w *
                    sumN B (fun b => kc b * rho b * Delta b * phi_amp b)
                  + (Step02_cpi B M eta_pi / sig_pi ^ 2) *
                    sumN B (fun b => ka b * rho b * Delta b * R_act b * psi_amp b)
                  + Step02_ceta B M eta_f *
                    sumN B (fun b =>
                      (i_amp b + gamma * rho b * f_s b - f_sp b) * psi_sp_amp b)) := by
              rw [hfw, hfpi, hfeta]
          _ = eta_mu * (theta_pi - theta_mu)
                + Step02_cw B N eta_w *
                    sumN B (fun b => kc b * rho b * Delta b * phi_amp b)
                + (Step02_cpi B M eta_pi / sig_pi ^ 2) *
                    sumN B (fun b => ka b * rho b * Delta b * R_act b * psi_amp b)
                + Step02_ceta B M eta_f *
                    sumN B (fun b =>
                      (i_amp b + gamma * rho b * f_s b - f_sp b) * psi_sp_amp b) := by
              ring
      · refine ⟨?_, ?_⟩
        · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
          have hsqrtB_mul : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
            Real.mul_self_sqrt (le_of_lt hBpos)
          have hsqrtB_ne : Real.sqrt (B : ℝ) ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at hsqrtB_mul
            linarith
          unfold Step02_cw
          by_cases hNsqrt0 : Real.sqrt (N : ℝ) = 0
          · simp [hNsqrt0]
          · have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
            have hden1 : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hB_ne hNsqrt0
            have hden2 : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsqrtB_ne hNsqrt0
            have hm : Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) = (B : ℝ) * Real.sqrt (N : ℝ) := by
              rw [← mul_assoc, hsqrtB_mul]
            field_simp [hden1, hden2]
            calc
              Real.sqrt (B : ℝ) * eta_w * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
                  = eta_w * (Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) := by
                    ring
              _ = eta_w * ((B : ℝ) * Real.sqrt (N : ℝ)) := by
                    rw [hm]
        · unfold Step02_feta
          set qs : ℝ := dot M eta_vec psi_vec_s / Real.sqrt (M : ℝ)
          set qsp : ℝ := dot M eta_vec psi_vec_sp / Real.sqrt (M : ℝ)
          ring

end V0171Cert
