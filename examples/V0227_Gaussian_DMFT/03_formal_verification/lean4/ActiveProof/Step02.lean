import DMFTFoundations

noncomputable section

namespace V0227Cert

open DMFTFoundations

theorem v0227_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi sig_mu tau xi eta_w eta_pi : ℝ)
    (phi : ℕ → Vec) (w w_R theta_pi psi_s : Vec)
    (s s_next : ℕ)
    (u : ℕ) (next1 : ℕ → ℕ) (next2 : ℕ → ℕ → ℕ)
    (G : ℕ → ℕ → ℕ → ℝ)
    (fstar rho Delta : ℝ) :
    (dirac_eval u (fun x1 =>
        dirac_eval (next1 x1) (fun x2 =>
          dirac_eval (next2 x1 x2) (fun x3 => G x1 x2 x3))) =
      G u (next1 u) (next2 u (next1 u))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (fstar * force_pi sig_pi rho Delta (tau + sig_mu * xi) =
      fstar * rho * Delta * (tau + sig_mu * xi) * (1 / sig_pi ^ 2)) ∧
    (dot M
        (fun j => (fstar * force_pi sig_pi rho Delta (tau + sig_mu * xi)) * psi_s j)
        theta_pi =
      (fstar * force_pi sig_pi rho Delta (tau + sig_mu * xi)) * dot M psi_s theta_pi) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) =
      eta_w / Real.sqrt (N : ℝ)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ) =
      eta_pi / Real.sqrt (M : ℝ)) := by
  have hDirac :
      dirac_eval u (fun x1 =>
          dirac_eval (next1 x1) (fun x2 =>
            dirac_eval (next2 x1 x2) (fun x3 => G x1 x2 x3))) =
        G u (next1 u) (next2 u (next1 u)) := by
    rw [eq06_dirac_embedding_elimination u next1
      (fun x1 x2 => dirac_eval (next2 x1 x2) (fun x3 => G x1 x2 x3))]
    rfl
  have hTD :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) :=
    eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hForce :
      fstar * force_pi sig_pi rho Delta (tau + sig_mu * xi) =
        fstar * rho * Delta * (tau + sig_mu * xi) * (1 / sig_pi ^ 2) := by
    unfold force_pi
    ring
  have hProj :
      dot M
          (fun j => (fstar * force_pi sig_pi rho Delta (tau + sig_mu * xi)) * psi_s j)
          theta_pi =
        (fstar * force_pi sig_pi rho Delta (tau + sig_mu * xi)) * dot M psi_s theta_pi :=
    dot_scale_l M
      (fstar * force_pi sig_pi rho Delta (tau + sig_mu * xi)) psi_s theta_pi
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hNsqrt : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have hMsqrt : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hNsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hNsqrt
  have hMsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hMsqrt
  have hBN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
    mul_ne_zero hBne hNsqrt_ne
  have hBM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
    mul_ne_zero hBne hMsqrt_ne
  have hcw :
      (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) =
        eta_w / Real.sqrt (N : ℝ) := by
    field_simp [hBN_ne, hNsqrt_ne] <;> ring
  have hcpi :
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ) =
        eta_pi / Real.sqrt (M : ℝ) := by
    field_simp [hBM_ne, hMsqrt_ne] <;> ring
  exact ⟨hDirac, hTD, hForce, hProj, hcw, hcpi⟩

end V0227Cert
