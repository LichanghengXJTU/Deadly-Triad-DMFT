import DMFTFoundations

noncomputable section

namespace V0092Cert

open DMFTFoundations

theorem v0092_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma sig_pi rho Delta R_act eta_w eta_pi eta_f k_c k_a i_s : ℝ)
    (phi psi : ℕ → Vec) (w w_R eta : Vec) (s s_next i : ℕ)
    (Phi : Param4)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B) (hsig : sig_pi ≠ 0) :
    (dirac_eval Phi (fun p =>
        dirac_eval p.p4_aux (fun aux =>
          proj_V N phi p.p4_w s + gamma * proj_V N phi p.p4_pi s_next +
            dot N p.p4_mu aux)) =
      proj_V N phi Phi.p4_w s + gamma * proj_V N phi Phi.p4_pi s_next +
        dot N Phi.p4_mu Phi.p4_aux) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        ((B : ℝ) * (k_c * rho * Delta * phi s i)) =
      eta_w * (k_c * rho * Delta * phi s i) / Real.sqrt (N : ℝ)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((B : ℝ) * (k_a * force_pi sig_pi rho Delta R_act * psi s i)) =
      eta_pi * k_a * rho * Delta * R_act * psi s i /
        (Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    (i_s + gamma * rho * (1 + dot M eta (psi s) / Real.sqrt (M : ℝ)) -
        (1 + dot M eta (psi s_next) / Real.sqrt (M : ℝ)) =
      (i_s + gamma * rho - 1) +
        (Real.sqrt (M : ℝ))⁻¹ *
          (gamma * rho * dot M eta (psi s) - dot M eta (psi s_next))) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((B : ℝ) *
          ((i_s + gamma * rho * (1 + dot M eta (psi s) / Real.sqrt (M : ℝ)) -
            (1 + dot M eta (psi s_next) / Real.sqrt (M : ℝ))) *
            psi s_next i)) =
      eta_f *
        (i_s + gamma * rho * (1 + dot M eta (psi s) / Real.sqrt (M : ℝ)) -
          (1 + dot M eta (psi s_next) / Real.sqrt (M : ℝ))) *
        psi s_next i / Real.sqrt (M : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hMsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  have hd :
      dirac_eval Phi (fun p =>
          dirac_eval p.p4_aux (fun aux =>
            proj_V N phi p.p4_w s + gamma * proj_V N phi p.p4_pi s_next +
              dot N p.p4_mu aux)) =
        proj_V N phi Phi.p4_w s + gamma * proj_V N phi Phi.p4_pi s_next +
          dot N Phi.p4_mu Phi.p4_aux := by
    exact eq06_dirac_embedding_elimination Phi
      (fun p : Param4 => p.p4_aux)
      (fun p aux =>
        proj_V N phi p.p4_w s + gamma * proj_V N phi p.p4_pi s_next +
          dot N p.p4_mu aux)
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hw :
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          ((B : ℝ) * (k_c * rho * Delta * phi s i)) =
        eta_w * (k_c * rho * Delta * phi s i) / Real.sqrt (N : ℝ) := by
    field_simp [hBne, hNsqrt_ne]; ring
  have hpi :
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((B : ℝ) * (k_a * force_pi sig_pi rho Delta R_act * psi s i)) =
        eta_pi * k_a * rho * Delta * R_act * psi s i /
          (Real.sqrt (M : ℝ) * sig_pi ^ 2) := by
    unfold force_pi
    field_simp [hBne, hMsqrt_ne, hsig2]; ring
  have heta :
      i_s + gamma * rho * (1 + dot M eta (psi s) / Real.sqrt (M : ℝ)) -
          (1 + dot M eta (psi s_next) / Real.sqrt (M : ℝ)) =
        (i_s + gamma * rho - 1) +
          (Real.sqrt (M : ℝ))⁻¹ *
            (gamma * rho * dot M eta (psi s) - dot M eta (psi s_next)) := by
    field_simp [hMsqrt_ne]; ring
  have h_eta_scale (X : ℝ) :
      (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((B : ℝ) * (X * psi s_next i)) =
        eta_f * X * psi s_next i / Real.sqrt (M : ℝ) := by
    field_simp [hBne, hMsqrt_ne]; ring
  have hetaScale :
      (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          ((B : ℝ) *
            ((i_s + gamma * rho * (1 + dot M eta (psi s) / Real.sqrt (M : ℝ)) -
              (1 + dot M eta (psi s_next) / Real.sqrt (M : ℝ))) *
              psi s_next i)) =
        eta_f *
          (i_s + gamma * rho * (1 + dot M eta (psi s) / Real.sqrt (M : ℝ)) -
            (1 + dot M eta (psi s_next) / Real.sqrt (M : ℝ))) *
          psi s_next i / Real.sqrt (M : ℝ) := by
    exact h_eta_scale (i_s + gamma * rho * (1 + dot M eta (psi s) / Real.sqrt (M : ℝ)) -
      (1 + dot M eta (psi s_next) / Real.sqrt (M : ℝ)))
  exact ⟨hd, htd, hw, hpi, heta, hetaScale⟩

end V0092Cert
