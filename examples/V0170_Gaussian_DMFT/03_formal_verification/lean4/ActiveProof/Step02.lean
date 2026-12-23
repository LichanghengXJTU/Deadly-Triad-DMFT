import DMFTFoundations

noncomputable section

namespace V0170Cert

open DMFTFoundations

def Step02_cw (B N : ℕ) (etaw : ℝ) : ℝ :=
  etaw / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (B M : ℕ) (etapi : ℝ) : ℝ :=
  etapi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_ceta (B M : ℕ) (etaf : ℝ) : ℝ :=
  etaf / ((B : ℝ) * Real.sqrt (M : ℝ))

theorem v0170_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 Y4 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (t4 : Y1 → Y2 → Y3 → Y4)
    (G : Y1 → Y2 → Y3 → Y4 → ℝ)
    (N M B : ℕ)
    (hB : 0 < B) (hM : 0 < M) (hN : 0 < N)
    (gamma sig_pi rho Delta R_act etaw etapi etaf k0 : ℝ)
    (hsig : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R psi : Vec) (s s_next j : ℕ)
    (sumFw iS feta feta_next psip eta_mu theta_pi theta_mu : ℝ) :
    (dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 =>
          dirac_eval (t4 y1 y2 y3) (fun y4 => G y1 y2 y3 y4))))
      = G t1 (t2 t1) (t3 t1 (t2 t1))
          (t4 t1 (t2 t1) (t3 t1 (t2 t1)))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun k => w_R k - w k) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (Real.sqrt (B : ℝ) * Step02_cw B N etaw =
      etaw / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) ∧
    ((Real.sqrt (B : ℝ) * Step02_cw B N etaw) *
        (sumFw / Real.sqrt (B : ℝ)) =
      Step02_cw B N etaw * sumFw) ∧
    (Step02_cpi B M etapi *
        (k0 * force_pi sig_pi rho Delta R_act * psi j) =
      etapi * k0 * force_pi sig_pi rho Delta R_act * psi j /
        ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (Step02_ceta B M etaf *
        ((iS + gamma * rho * feta - feta_next) * psip) =
      etaf * psip * (iS + gamma * rho * feta - feta_next) /
        ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (eta_mu * (theta_pi - theta_mu) =
      eta_mu * theta_pi - eta_mu * theta_mu) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsB : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hBpos)
  have hsM : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
  have hsN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hNpos)
  have hBne : (B : ℝ) ≠ 0 := ne_of_gt hBpos
  have hBsq_sq : (Real.sqrt (B : ℝ)) ^ 2 = (B : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg B)
  have hBN_ne : (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hBne hsN
  have hBM_ne : (B : ℝ) * Real.sqrt (M : ℝ) ≠ 0 := mul_ne_zero hBne hsM
  have hBNsqrt_ne : Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ) ≠ 0 := mul_ne_zero hsB hsN
  have hsig2 : sig_pi ^ 2 ≠ 0 := by
    simpa [pow_two] using mul_ne_zero hsig hsig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dirac_eval]
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold Step02_cw
    field_simp [hsB, hBN_ne, hBNsqrt_ne]
    ring_nf
    rw [hBsq_sq]
    ring
  · unfold Step02_cw
    field_simp [hsB, hBN_ne]
    ring
  · unfold Step02_cpi force_pi
    field_simp [hBM_ne, hsig2]
    ring_nf
  · unfold Step02_ceta
    field_simp [hBM_ne]
    ring
  · ring

end V0170Cert

end
