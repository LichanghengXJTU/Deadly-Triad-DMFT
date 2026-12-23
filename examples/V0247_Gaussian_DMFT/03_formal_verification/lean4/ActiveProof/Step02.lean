import DMFTFoundations

noncomputable section

namespace V0247Cert

open DMFTFoundations

theorem v0247_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma eta_w eta_pi kc ka rho Delta R_act phi_s psi_s sig_pi : ℝ)
    (hsig : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    {Y1 Y2 Y3 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1
      (fun y1 =>
        dirac_eval (t2 y1)
          (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)))
    ∧
    (force_pi sig_pi rho Delta R_act * sig_pi ^ 2 = rho * Delta * R_act)
    ∧
    (let c_w : ℝ := eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))
     let c_pi : ℝ := eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))
     let kappa_w : ℝ := Real.sqrt (B : ℝ) * c_w
     let kappa_pi : ℝ := Real.sqrt (B : ℝ) * c_pi
     let F_w : ℝ := kc * rho * Delta * phi_s
     let F_pi : ℝ := ka * force_pi sig_pi rho Delta R_act * psi_s
     c_w * F_w + c_pi * F_pi =
       (kappa_w / Real.sqrt (B : ℝ)) * F_w +
         (kappa_pi / Real.sqrt (B : ℝ)) * F_pi) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))]
    rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
    unfold force_pi
    field_simp [hsig2] <;> ring
  · dsimp only
    have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
    have hBsqrtNe : Real.sqrt (B : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hBposR)
    have hNsqrtNe : Real.sqrt (N : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hNposR)
    have hMsqrtNe : Real.sqrt (M : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hMposR)
    have hBN : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hBne hNsqrtNe
    have hBM : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero hBne hMsqrtNe
    field_simp [hBne, hBsqrtNe, hNsqrtNe, hMsqrtNe, hBN, hBM] <;> ring

end V0247Cert
