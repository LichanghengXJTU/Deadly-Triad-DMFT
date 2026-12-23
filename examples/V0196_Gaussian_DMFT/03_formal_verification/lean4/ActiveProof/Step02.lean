import DMFTFoundations

noncomputable section

namespace V0196Cert

open DMFTFoundations

def Step02_c_w (B N : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_c_pi (B M : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_c_eta (B M : ℕ) (eta_f : ℝ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_fcur (M : ℕ) (eta psi_s : Vec) : ℝ :=
  1 + dot M eta psi_s / Real.sqrt (M : ℝ)

theorem v0196_step02_dirac_embedding_and_td_decomp
    (N M B L : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma eta_w eta_pi eta_f eta_mu sig_pi : ℝ)
    (phi psi : ℕ → Vec)
    (w_R : Vec) (P4 : Param4)
    (s s_next j : ℕ)
    (t1 : ℕ) (t2 : ℕ → ℕ) (G : ℕ → ℕ → ℝ)
    (sb tb : ℕ → ℕ)
    (rho Delta R_act fstar fnext i_next : ℕ → ℝ)
    (hsig : sig_pi ≠ 0) :
    (dirac_eval t1
      (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P4.p4_w s_next -
        proj_V N phi P4.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun q => w_R q - P4.p4_w q) (phi s) +
          gamma * dot N P4.p4_w (phi s_next))) ∧
    (sumN M (fun q => eta_mu * (P4.p4_pi q - P4.p4_mu q)) =
      eta_mu * (sumN M P4.p4_pi - sumN M P4.p4_mu)) ∧
    (force_pi sig_pi (rho 0) (Delta 0) (R_act 0) =
      (rho 0 * Delta 0 * R_act 0) * (1 / sig_pi ^ 2)) ∧
    (Step02_c_w B N eta_w * ((B : ℝ) * Real.sqrt (N : ℝ)) = eta_w) ∧
    (Step02_c_pi B M eta_pi * ((B : ℝ) * Real.sqrt (M : ℝ)) = eta_pi) ∧
    (Step02_c_eta B M eta_f * ((B : ℝ) * Real.sqrt (M : ℝ)) = eta_f) ∧
    (sumN B (fun b =>
        Step02_c_pi B M eta_pi *
          (fstar b * force_pi sig_pi (rho b) (Delta b) (R_act b) * psi (sb b) j)) =
      Step02_c_pi B M eta_pi *
        sumN B (fun b =>
          fstar b * force_pi sig_pi (rho b) (Delta b) (R_act b) * psi (sb b) j)) ∧
    (sumN B (fun b =>
        Step02_c_w B N eta_w *
          (Step02_fcur M P4.p4_aux (psi (sb b)) * rho b * Delta b *
            phi (sb b) j)) =
      Step02_c_w B N eta_w *
        sumN B (fun b =>
          Step02_fcur M P4.p4_aux (psi (sb b)) * rho b * Delta b *
            phi (sb b) j)) ∧
    (sumN B (fun b =>
        Step02_c_eta B M eta_f *
          ((i_next b + gamma * rho b *
              Step02_fcur M P4.p4_aux (psi (sb b)) - fnext b) *
            psi (tb b) j)) =
      Step02_c_eta B M eta_f *
        sumN B (fun b =>
          (i_next b + gamma * rho b *
              Step02_fcur M P4.p4_aux (psi (sb b)) - fnext b) *
            psi (tb b) j)) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsqrtNpos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hsqrtMpos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hdenN : ((B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 :=
    mul_ne_zero (ne_of_gt hBpos) (ne_of_gt hsqrtNpos)
  have hdenM : ((B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 :=
    mul_ne_zero (ne_of_gt hBpos) (ne_of_gt hsqrtMpos)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi P4.p4_w w_R s s_next
  · rw [sumN_scale_l, sumN_minus]
  · unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · unfold Step02_c_w
    field_simp [hdenN]
  · unfold Step02_c_pi
    field_simp [hdenM]
  · unfold Step02_c_eta
    field_simp [hdenM]
  · exact sumN_scale_l B (Step02_c_pi B M eta_pi)
      (fun b => fstar b * force_pi sig_pi (rho b) (Delta b) (R_act b) * psi (sb b) j)
  · exact sumN_scale_l B (Step02_c_w B N eta_w)
      (fun b => Step02_fcur M P4.p4_aux (psi (sb b)) * rho b * Delta b * phi (sb b) j)
  · exact sumN_scale_l B (Step02_c_eta B M eta_f)
      (fun b => (i_next b + gamma * rho b *
          Step02_fcur M P4.p4_aux (psi (sb b)) - fnext b) * psi (tb b) j)

end V0196Cert
