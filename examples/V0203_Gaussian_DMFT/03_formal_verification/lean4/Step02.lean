import DMFTFoundations

noncomputable section

namespace V0203Cert

open DMFTFoundations

theorem v0203_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*}
    (d1 : Y1) (d2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ)
    (sB : ℝ) (hsB_sq : sB ^ 2 = (B : ℝ)) (hsB_ne : sB ≠ 0)
    (gamma sig_pi sig_mu eta_w eta_pi rho Delta tau xi kc : ℝ)
    (hsN : Real.sqrt (N : ℝ) ≠ 0)
    (hsM : Real.sqrt (M : ℝ) ≠ 0)
    (hsigpi : sig_pi ≠ 0)
    (w w_R : Vec)
    (phi psi : ℕ → Vec)
    (s s_next : ℕ) :
    dirac_eval d1 (fun z => dirac_eval (d2 z) (fun y => G z y)) = G d1 (d2 d1)
    ∧ proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))
    ∧ eta_pi * force_pi sig_pi rho Delta (tau + sig_mu * xi) =
      eta_pi * rho * Delta * (tau + sig_mu * xi) / sig_pi ^ 2
    ∧ (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ) *
        force_pi sig_pi rho Delta (tau + sig_mu * xi) =
      eta_pi * force_pi sig_pi rho Delta (tau + sig_mu * xi) /
        Real.sqrt (M : ℝ)
    ∧ sB * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
      eta_w / (sB * Real.sqrt (N : ℝ))
    ∧ dot N (fun j => ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) *
        (kc * rho * Delta)) * phi s j) w =
      (eta_w * kc * rho * Delta / Real.sqrt (N : ℝ)) * dot N (phi s) w
    ∧ dot M (fun _ => (0 : ℝ)) (psi s) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination d1 d2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    field_simp [pow_ne_zero 2 hsigpi]
    ring_nf
  · have hsB_M_ne : sB * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hsB_ne hsM
    have hsB2_M_ne : sB ^ 2 * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hsB_ne) hsM
    unfold force_pi
    rw [← hsB_sq]
    field_simp [hsB_ne, hsM, pow_ne_zero 2 hsB_ne, hsB_M_ne, hsB2_M_ne,
      pow_ne_zero 2 hsigpi]
    ring_nf
  · have hsB_N_ne : sB * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsB_ne hsN
    have hsB2_N_ne : sB ^ 2 * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hsB_ne) hsN
    calc
      sB * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
          = eta_w * sB / ((B : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = eta_w * sB / (sB ^ 2 * Real.sqrt (N : ℝ)) := by rw [← hsB_sq]
      _ = eta_w / (sB * Real.sqrt (N : ℝ)) := by
          field_simp [hsB_ne, hsN, pow_ne_zero 2 hsB_ne, hsB_N_ne, hsB2_N_ne]
          ring_nf
  · have hsB_N_ne : sB * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsB_ne hsN
    have hsB2_N_ne : sB ^ 2 * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hsB_ne) hsN
    have hscalar :
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) * (kc * rho * Delta) =
          eta_w * kc * rho * Delta / Real.sqrt (N : ℝ) := by
      calc
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) * (kc * rho * Delta)
            = (eta_w / (sB ^ 2 * Real.sqrt (N : ℝ))) * (sB ^ 2) * (kc * rho * Delta) := by
                rw [← hsB_sq]
        _ = eta_w * kc * rho * Delta / Real.sqrt (N : ℝ) := by
              field_simp [hsB_ne, hsN, pow_ne_zero 2 hsB_ne, hsB_N_ne, hsB2_N_ne]
              ring_nf
    have hcoef :
        (fun j : ℕ => ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) * (kc * rho * Delta)) * phi s j) =
        (fun j : ℕ => (eta_w * kc * rho * Delta / Real.sqrt (N : ℝ)) * phi s j) := by
      funext j
      rw [hscalar]
    rw [hcoef]
    exact dot_scale_l N (eta_w * kc * rho * Delta / Real.sqrt (N : ℝ)) (phi s) w
  · exact dot_zero_l M (psi s)

end V0203Cert
