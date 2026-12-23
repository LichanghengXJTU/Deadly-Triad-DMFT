import DMFTFoundations

noncomputable section

namespace V0261Cert

open DMFTFoundations

theorem v0261_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi rho Delta R_act : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R theta_pi theta_mu eta : Vec)
    (s s_next j : ℕ)
    (b_pi b_mu : ℝ)
    (f_eta_cur f_eta_next i_now k_a : ℝ)
    (c_w c_pi c_eta kw : ℝ)
    (tau : ℝ)
    (H : ℝ → ℝ → ℝ)
    (hB : 0 < B)
    (hkw : kw = Real.sqrt (B : ℝ) * c_w)
    (hf_cur : f_eta_cur = 1 + (Real.sqrt (M : ℝ))⁻¹ * dot M eta (psi s))
    : (dirac_eval Delta (fun d => dirac_eval tau (fun t => H d t)) = H Delta tau)
      ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
          (Real.sqrt (N : ℝ))⁻¹ *
            (dot N (fun q => w_R q - w q) (phi s) + gamma * dot N w (phi s_next)))
      ∧ (c_w * f_eta_cur * rho * Delta * (phi s j) =
          (kw * f_eta_cur * rho * Delta * (phi s j)) / Real.sqrt (B : ℝ))
      ∧ (kw ^ 2 = (B : ℝ) * c_w ^ 2)
      ∧ (c_pi * k_a * force_pi sig_pi rho Delta R_act * (psi s j) =
          c_pi * k_a * rho * Delta * R_act / sig_pi ^ 2 * (psi s j))
      ∧ (c_pi * k_a * rho * Delta * R_act / sig_pi ^ 2 * (psi s j) =
          c_pi * k_a * rho * Delta * (psi s j) * (R_act / sig_pi ^ 2))
      ∧ (c_eta * (i_now + gamma * rho * f_eta_cur - f_eta_next) * (psi s_next j) =
          c_eta * i_now * (psi s_next j)
            + c_eta * gamma * rho * f_eta_cur * (psi s_next j)
            - c_eta * f_eta_next * (psi s_next j))
      ∧ (f_eta_cur - 1 = (Real.sqrt (M : ℝ))⁻¹ * dot M eta (psi s))
      ∧ ((b_mu - b_pi) + (Real.sqrt (M : ℝ))⁻¹ *
            dot M (fun q => theta_mu q - theta_pi q) (psi s) =
          (b_mu - b_pi) + (Real.sqrt (M : ℝ))⁻¹ *
            (dot M theta_mu (psi s) - dot M theta_pi (psi s))) := by
  have hdirac :
      dirac_eval Delta (fun d => dirac_eval tau (fun t => H d t)) = H Delta tau := by
    exact eq06_dirac_embedding_elimination Delta (fun _ : ℝ => tau) (fun d t => H d t)
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun q => w_R q - w q) (phi s) + gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hB_real : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast hB
  have hsqrt_pos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hB_real
  have hsqrt_ne : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
  have hwforce :
      c_w * f_eta_cur * rho * Delta * (phi s j) =
        (kw * f_eta_cur * rho * Delta * (phi s j)) / Real.sqrt (B : ℝ) := by
    rw [hkw]
    field_simp [hsqrt_ne]
    ring
  have hkw2 : kw ^ 2 = (B : ℝ) * c_w ^ 2 := by
    rw [hkw]
    have hsq : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := Real.sq_sqrt (le_of_lt hB_real)
    calc
      (Real.sqrt (B : ℝ) * c_w) ^ 2 = Real.sqrt (B : ℝ) ^ 2 * c_w ^ 2 := by ring
      _ = (B : ℝ) * c_w ^ 2 := by rw [hsq]
  have hactor :
      c_pi * k_a * force_pi sig_pi rho Delta R_act * (psi s j) =
        c_pi * k_a * rho * Delta * R_act / sig_pi ^ 2 * (psi s j) := by
    unfold force_pi
    ring
  have hactor_factor :
      c_pi * k_a * rho * Delta * R_act / sig_pi ^ 2 * (psi s j) =
        c_pi * k_a * rho * Delta * (psi s j) * (R_act / sig_pi ^ 2) := by
    ring
  have heta :
      c_eta * (i_now + gamma * rho * f_eta_cur - f_eta_next) * (psi s_next j) =
        c_eta * i_now * (psi s_next j)
          + c_eta * gamma * rho * f_eta_cur * (psi s_next j)
          - c_eta * f_eta_next * (psi s_next j) := by
    ring
  have heta_feature :
      f_eta_cur - 1 = (Real.sqrt (M : ℝ))⁻¹ * dot M eta (psi s) := by
    rw [hf_cur]
    ring
  have htau :
      (b_mu - b_pi) + (Real.sqrt (M : ℝ))⁻¹ *
          dot M (fun q => theta_mu q - theta_pi q) (psi s) =
        (b_mu - b_pi) + (Real.sqrt (M : ℝ))⁻¹ *
          (dot M theta_mu (psi s) - dot M theta_pi (psi s)) := by
    rw [dot_sub_l M theta_mu theta_pi (psi s)]
  refine ⟨hdirac, htd, hwforce, hkw2, hactor, hactor_factor, heta, heta_feature, htau⟩

end V0261Cert

end
