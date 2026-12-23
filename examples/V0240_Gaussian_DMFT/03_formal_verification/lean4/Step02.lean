import DMFTFoundations

noncomputable section

namespace V0240Cert

open DMFTFoundations

theorem v0240_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (eta_w eta_pi eta_mu gamma sig_pi : ℝ)
    (h_sig_pi : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w_R : Vec) (p : Param3) (s s_next : ℕ)
    (rho_b Delta_b R_b : ℕ → ℝ) (Fw : ℝ)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi p.p_w s_next -
        proj_V N phi p.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - p.p_w j) (phi s) +
          gamma * dot N p.p_w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * ((B : ℝ) * Fw) =
      (eta_w / Real.sqrt (N : ℝ)) * Fw) ∧
    (sumN B (fun b => force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) =
      (sig_pi ^ 2)⁻¹ *
        sumN B (fun b => rho_b b * Delta_b b * R_b b)) ∧
    (dot N (fun j => eta_mu * p.p_pi j + (1 - eta_mu) * p.p_mu j) (phi s) =
      eta_mu * dot N p.p_pi (phi s) +
        (1 - eta_mu) * dot N p.p_mu (phi s)) := by
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNpos
  have hNsqrt : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hNsqrt_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold dirac_eval
    rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi p.p_w w_R s s_next
  · field_simp [hBne, hNsqrt]
    ring
  · rw [← sumN_scale_l B ((sig_pi ^ 2)⁻¹) (fun b => rho_b b * Delta_b b * R_b b)]
    apply sumN_ext
    intro b hb
    unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · rw [dot_add_l, dot_scale_l, dot_scale_l]

end V0240Cert
