import DMFTFoundations

noncomputable section

namespace V0194Cert

open DMFTFoundations

theorem v0194_step02_dirac_embedding_and_td_decomp
    (N : ℕ) (gamma sig_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ)
    (sB sN sM : ℝ)
    (Delta eta_w eta_pi eta_f rho R_act f_eta f_eta_next i_next phi_s psi_s psi_next : ℝ)
    (eta_mu theta_pi theta_mu : ℝ)
    (hB : sB ≠ 0) (hN : sN ≠ 0) (hM : sM ≠ 0) (hSig : sig_pi ≠ 0) :
    (dirac_eval ((s, Delta) : ℕ × ℝ)
        (fun y1 : ℕ × ℝ => dirac_eval ((s_next, y1.2) : ℕ × ℝ)
          (fun y2 : ℕ × ℝ => (y1.1 : ℝ) + y2.2)) = (s : ℝ) + Delta) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    ((eta_w / (sB * sN)) * (f_eta * rho * Delta * phi_s) +
      (eta_pi / (sB * sM)) * (force_pi sig_pi rho Delta R_act * psi_s) +
      (eta_f / (sB * sM)) *
          ((i_next + gamma * rho * f_eta - f_eta_next) * psi_next) =
      (eta_w * f_eta * rho * Delta * phi_s) / (sB * sN) +
      (eta_pi * rho * Delta * R_act * psi_s) /
          (sB * sM * sig_pi ^ 2) +
      (eta_f * (i_next + gamma * rho * f_eta - f_eta_next) * psi_next) /
          (sB * sM)) ∧
    (eta_mu * (theta_pi - theta_mu) = eta_mu * theta_pi - eta_mu * theta_mu) := by
  have hBN : sB * sN ≠ 0 := mul_ne_zero hB hN
  have hBM : sB * sM ≠ 0 := mul_ne_zero hB hM
  have hSig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hSig
  have hBMsig2 : sB * sM * sig_pi ^ 2 ≠ 0 := mul_ne_zero hBM hSig2
  constructor
  · exact eq06_dirac_embedding_elimination
      (Y1 := ℕ × ℝ) (Y2 := ℕ × ℝ)
      ((s, Delta) : ℕ × ℝ)
      (fun y1 : ℕ × ℝ => ((s_next, y1.2) : ℕ × ℝ))
      (fun (y1 : ℕ × ℝ) (y2 : ℕ × ℝ) => (y1.1 : ℝ) + y2.2)
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · unfold force_pi
    field_simp [hBN, hBM, hSig2, hBMsig2]
    ring
  · ring

end V0194Cert
