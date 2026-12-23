import DMFTFoundations

noncomputable section

namespace V0244Cert

open DMFTFoundations

theorem v0244_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi rho Delta R_act eta_w eta_pi eta_f
      i_src f_eta_s f_eta_next psi_s : ℝ)
    (hsig_pi : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w_R : Vec) (P : Param4) (s s_next : ℕ)
    (t2 : ℕ → ℕ) (t3 : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℝ) :
    dirac_eval s
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        G s (t2 s) (t3 s (t2 s))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next - proj_V N phi P.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p4_w j) (phi s) +
          gamma * dot N P.p4_w (phi s_next)))
    ∧
    (force_pi sig_pi rho Delta R_act = rho * Delta * R_act * (1 / sig_pi ^ 2))
    ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta) *
          dot N P.p4_w (phi s) =
      (eta_w / (B : ℝ)) * rho * Delta * dot N P.p4_w (phi s) /
        Real.sqrt (N : ℝ))
    ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (force_pi sig_pi rho Delta R_act * f_eta_s) * psi_s =
      (eta_pi / (B : ℝ)) * rho * Delta * R_act * f_eta_s * psi_s /
        (sig_pi ^ 2 * Real.sqrt (M : ℝ)))
    ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (i_src + gamma * rho * f_eta_s - f_eta_next) * psi_s =
      (eta_f * i_src * psi_s / ((B : ℝ) * Real.sqrt (M : ℝ))) +
        (eta_f * gamma * rho * f_eta_s * psi_s / ((B : ℝ) * Real.sqrt (M : ℝ))) -
        (eta_f * f_eta_next * psi_s / ((B : ℝ) * Real.sqrt (M : ℝ)))) := by
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hBposR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hNroot_ne : Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hNposR)
  have hMroot_ne : Real.sqrt (M : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hMposR)
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hsig2_ne : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig_pi
  have hBN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero hBne hNroot_ne
  have hBM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero hBne hMroot_ne
  have hsigM_ne : sig_pi ^ 2 * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero hsig2_ne hMroot_ne
  have hDirac : dirac_eval s
        (fun y1 => dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        G s (t2 s) (t3 s (t2 s)) := by
    simp [dirac_eval]
  have hTD : proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next - proj_V N phi P.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p4_w j) (phi s) +
          gamma * dot N P.p4_w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s s_next
  have hForce : force_pi sig_pi rho Delta R_act = rho * Delta * R_act * (1 / sig_pi ^ 2) := by
    unfold force_pi
    rw [div_eq_mul_inv]
    ring
  have hWcoef : (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta) =
        (eta_w / (B : ℝ)) * rho * Delta / Real.sqrt (N : ℝ) := by
    field_simp [hBne, hNroot_ne, hBN_ne]
    ring
  have hW : (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta) *
          dot N P.p4_w (phi s) =
        (eta_w / (B : ℝ)) * rho * Delta * dot N P.p4_w (phi s) /
          Real.sqrt (N : ℝ) := by
    calc
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta) *
            dot N P.p4_w (phi s)
          = ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (rho * Delta)) *
            dot N P.p4_w (phi s) := by ring
      _ = ((eta_w / (B : ℝ)) * rho * Delta / Real.sqrt (N : ℝ)) *
            dot N P.p4_w (phi s) := by rw [hWcoef]
      _ = (eta_w / (B : ℝ)) * rho * Delta * dot N P.p4_w (phi s) /
            Real.sqrt (N : ℝ) := by ring
  have hPi : (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (force_pi sig_pi rho Delta R_act * f_eta_s) * psi_s =
        (eta_pi / (B : ℝ)) * rho * Delta * R_act * f_eta_s * psi_s /
          (sig_pi ^ 2 * Real.sqrt (M : ℝ)) := by
    unfold force_pi
    field_simp [hBne, hMroot_ne, hsig2_ne, hBM_ne, hsigM_ne]
    ring
  have hEta : (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (i_src + gamma * rho * f_eta_s - f_eta_next) * psi_s =
        (eta_f * i_src * psi_s / ((B : ℝ) * Real.sqrt (M : ℝ))) +
          (eta_f * gamma * rho * f_eta_s * psi_s / ((B : ℝ) * Real.sqrt (M : ℝ))) -
          (eta_f * f_eta_next * psi_s / ((B : ℝ) * Real.sqrt (M : ℝ))) := by
    field_simp [hBne, hMroot_ne, hBM_ne]
    ring
  exact ⟨hDirac, hTD, hForce, hW, hPi, hEta⟩

end V0244Cert
