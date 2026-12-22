import DMFTFoundations

noncomputable section

namespace V0037Cert

open DMFTFoundations

theorem v0037_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    {Y1 Y2 Y3 : Type}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (gamma i_reward rho Delta R_act sig_pi b_mu sigma_mu xi : ℝ)
    (phi psi : ℕ → Vec)
    (p : Param4) (w_R : Vec)
    (s s_next : ℕ)
    (eta_w eta_pi eta_f : ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi p.p4_w s_next
        - proj_V N phi p.p4_w s
       = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - p.p4_w j) (phi s)
            + gamma * dot N p.p4_w (phi s_next)))
    ∧ (force_pi sig_pi rho Delta R_act
       = rho * Delta * R_act * (1 / (sig_pi ^ 2)))
    ∧ ((b_mu + proj_V M psi p.p4_mu s + sigma_mu * xi)
          - proj_V M psi p.p4_pi s
       = ((b_mu + proj_V M psi p.p4_mu s)
            - proj_V M psi p.p4_pi s) + sigma_mu * xi)
    ∧ ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ)))
          * (i_reward + gamma * rho * (1 + proj_V M psi p.p4_aux s)
              - (1 + proj_V M psi p.p4_aux s_next))
       = eta_f
          * (i_reward + gamma * rho * (1 + proj_V M psi p.p4_aux s)
              - (1 + proj_V M psi p.p4_aux s_next))
          / ((B : ℝ) * Real.sqrt (M : ℝ)))
    ∧ ((eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)))
       = Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))))
    ∧ ((eta_pi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)))
       = Real.sqrt (B : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) := by
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNsqrtpos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNposR
  have hMsqrtpos : (0 : ℝ) < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMposR
  have hBsqrtpos : (0 : ℝ) < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hBposR
  have hNsqrtne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hNsqrtpos
  have hMsqrtne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hMsqrtpos
  have hBsqrtne : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt hBsqrtpos
  have hBsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hBposR)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1))
              (fun y3 => G t1 (t2 t1) y3) := by
              rw [eq06_dirac_embedding_elimination t1 t2
                (fun y1 y2 =>
                  dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))]
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
              rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi p.p4_w w_R s s_next
  · unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · ring
  · rw [div_eq_mul_inv]
    ring
  · have hdenN : (B : ℝ) * Real.sqrt (N : ℝ) =
        Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) := by
      calc
        (B : ℝ) * Real.sqrt (N : ℝ)
            = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * Real.sqrt (N : ℝ) := by
                rw [hBsq]
        _ = Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) := by
                ring
    rw [hdenN]
    have hProdN : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 :=
      mul_ne_zero hBsqrtne hNsqrtne
    have hProdN2 : Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 :=
      mul_ne_zero hBsqrtne hProdN
    field_simp [hBsqrtne, hNsqrtne, hProdN, hProdN2]
    ring
  · have hdenM : (B : ℝ) * Real.sqrt (M : ℝ) =
        Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)) := by
      calc
        (B : ℝ) * Real.sqrt (M : ℝ)
            = (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * Real.sqrt (M : ℝ) := by
                rw [hBsq]
        _ = Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)) := by
                ring
    rw [hdenM]
    have hProdM : Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 :=
      mul_ne_zero hBsqrtne hMsqrtne
    have hProdM2 : Real.sqrt (B : ℝ) * (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 :=
      mul_ne_zero hBsqrtne hProdM
    field_simp [hBsqrtne, hMsqrtne, hProdM, hProdM2]
    ring

end V0037Cert
