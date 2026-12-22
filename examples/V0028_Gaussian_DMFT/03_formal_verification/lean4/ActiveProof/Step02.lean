import DMFTFoundations

noncomputable section

namespace V0028Cert

open DMFTFoundations

theorem v0028_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (eta_w eta_pi sig_pi sig_mu gamma b_mu xi rho Delta R_act : ℝ)
    (phi : ℕ → Vec) (psi : Vec) (P : Param3) (w_R : Vec)
    (s s_next : ℕ)
    (Y1 Y2 Y3 : Type)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B) :
    (dirac_eval t1
      (fun y1 =>
        dirac_eval (t2 y1)
          (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p_w j) (phi s) +
          gamma * dot N P.p_w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act =
      rho * Delta * R_act * (1 / (sig_pi ^ 2))) ∧
    ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_mu psi + sig_mu * xi
        - (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_pi psi) =
      ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_mu psi)
        - (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_pi psi) + sig_mu * xi) ∧
    ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_mu psi)
        - (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_pi psi =
      b_mu + (Real.sqrt (M : ℝ))⁻¹ *
        dot M (fun j => P.p_mu j - P.p_pi j) psi) ∧
    ((eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) -
        Real.sqrt (B : ℝ) *
          (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) +
      (Real.sqrt (M : ℝ) *
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) -
        eta_pi / (B : ℝ)) = 0) := by
  have hdir :
      dirac_eval t1
        (fun y1 =>
          dirac_eval (t2 y1)
            (fun y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
        G t1 (t2 t1) (t3 t1 (t2 t1)) := by
    unfold dirac_eval
    rfl
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next - proj_V N phi P.p_w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - P.p_w j) (phi s) +
            gamma * dot N P.p_w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  have hforce :
      force_pi sig_pi rho Delta R_act =
        rho * Delta * R_act * (1 / (sig_pi ^ 2)) := by
    unfold force_pi
    rw [div_eq_mul_inv]
    ring
  have hR :
      ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_mu psi + sig_mu * xi
          - (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_pi psi) =
        ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_mu psi)
          - (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_pi psi) + sig_mu * xi) := by
    ring
  have htau :
      ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_mu psi)
          - (Real.sqrt (M : ℝ))⁻¹ * dot M P.p_pi psi =
        b_mu + (Real.sqrt (M : ℝ))⁻¹ *
          dot M (fun j => P.p_mu j - P.p_pi j) psi) := by
    rw [dot_sub_l M P.p_mu P.p_pi psi]
    ring
  have hBposR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBposR
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMposR
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNposR
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := le_of_lt hBposR
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := le_of_lt hMposR
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNposR
  have hBmulsq : Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ) = (B : ℝ) := Real.mul_self_sqrt hB0
  have hMmulsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM0
  have hNmulsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN0
  have hsB_ne : Real.sqrt (B : ℝ) ≠ 0 := by
    intro h0
    apply hBne
    rw [← hBmulsq, h0]
    norm_num
  have hsM_ne : Real.sqrt (M : ℝ) ≠ 0 := by
    intro h0
    apply hMne
    rw [← hMmulsq, h0]
    norm_num
  have hsN_ne : Real.sqrt (N : ℝ) ≠ 0 := by
    intro h0
    apply hNne
    rw [← hNmulsq, h0]
    norm_num
  have hBN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hBne hsN_ne
  have hBsN_ne : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsB_ne hsN_ne
  have hBM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsM_ne
  have hkw :
      Real.sqrt (B : ℝ) * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) =
        eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) := by
    field_simp [hBN_ne, hBsN_ne, hsN_ne]
    calc
      Real.sqrt (B : ℝ) * eta_w * (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
          = eta_w * (Real.sqrt (B : ℝ) * Real.sqrt (B : ℝ)) * Real.sqrt (N : ℝ) := by ring
      _ = eta_w * (B : ℝ) * Real.sqrt (N : ℝ) := by rw [hBmulsq]
      _ = eta_w * ((B : ℝ) * Real.sqrt (N : ℝ)) := by ring
  have hkpi :
      Real.sqrt (M : ℝ) * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) =
        eta_pi / (B : ℝ) := by
    field_simp [hBM_ne, hBne, hsM_ne]
    ring
  have hcouple :
      ((eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) -
          Real.sqrt (B : ℝ) *
            (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) +
        (Real.sqrt (M : ℝ) *
            (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) -
          eta_pi / (B : ℝ))) = 0 := by
    rw [hkw, hkpi]
    ring
  exact ⟨hdir, htd, hforce, hR, htau, hcouple⟩

end V0028Cert

end
