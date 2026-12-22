import DMFTFoundations

noncomputable section

namespace V0094Cert

open DMFTFoundations

def Step02_cw (N B : ℕ) (etaw : ℝ) : ℝ :=
  etaw / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_kw (N B : ℕ) (etaw : ℝ) : ℝ :=
  etaw / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (M B : ℕ) (etapi : ℝ) : ℝ :=
  etapi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_kpi (M B : ℕ) (etapi : ℝ) : ℝ :=
  etapi / (Real.sqrt (B : ℝ) * Real.sqrt (M : ℝ))

def Step02_Fw (kc rho Deltab phis : ℝ) : ℝ :=
  kc * rho * Deltab * phis

def Step02_Fpi (sig_pi ka rho Deltab Ract psis : ℝ) : ℝ :=
  ka * force_pi sig_pi rho Deltab Ract * psis

theorem v0094_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (etaw etapi sig_pi gamma : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ)
    (Y1 Y2 : Type*) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (kc ka rho Deltab phis Ract psis : ℝ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (hsigpi : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (Real.sqrt (B : ℝ) * Step02_cw N B etaw = Step02_kw N B etaw) ∧
    (Real.sqrt (B : ℝ) * Step02_cpi M B etapi = Step02_kpi M B etapi) ∧
    (Step02_cw N B etaw * (B : ℝ) * Step02_Fw kc rho Deltab phis =
      Step02_kw N B etaw * Real.sqrt (B : ℝ) *
        Step02_Fw kc rho Deltab phis) ∧
    (Step02_cpi M B etapi * (B : ℝ) *
        Step02_Fpi sig_pi ka rho Deltab Ract psis =
      Step02_kpi M B etapi * Real.sqrt (B : ℝ) *
        Step02_Fpi sig_pi ka rho Deltab Ract psis) ∧
    (ka * force_pi sig_pi rho Deltab Ract * psis * sig_pi ^ 2 =
      ka * rho * Deltab * Ract * psis) := by
  have hB_real_pos : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast hB
  have hB_ne : (B : ℝ) ≠ 0 := ne_of_gt hB_real_pos
  have hB_nonneg : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hBsq2 : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) := Real.sq_sqrt hB_nonneg
  have hsB : Real.sqrt (B : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hB_real_pos)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast hN
  have hsN : Real.sqrt (N : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hN_real_pos)
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by
    exact_mod_cast hM
  have hsM : Real.sqrt (M : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hM_real_pos)
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi

  have hcw : Real.sqrt (B : ℝ) * Step02_cw N B etaw = Step02_kw N B etaw := by
    unfold Step02_cw Step02_kw
    field_simp [hsB, hsN, hB_ne]
    ring_nf
    rw [hBsq2]
    ring

  have hcpi : Real.sqrt (B : ℝ) * Step02_cpi M B etapi = Step02_kpi M B etapi := by
    unfold Step02_cpi Step02_kpi
    field_simp [hsB, hsM, hB_ne]
    ring_nf
    rw [hBsq2]
    ring

  have hcw_scale : Step02_cw N B etaw * (B : ℝ) = Step02_kw N B etaw * Real.sqrt (B : ℝ) := by
    unfold Step02_cw Step02_kw
    field_simp [hsB, hsN, hB_ne]
    ring

  have hcpi_scale : Step02_cpi M B etapi * (B : ℝ) = Step02_kpi M B etapi * Real.sqrt (B : ℝ) := by
    unfold Step02_cpi Step02_kpi
    field_simp [hsB, hsM, hB_ne]
    ring

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · exact hcw
  · exact hcpi
  · calc
      Step02_cw N B etaw * (B : ℝ) * Step02_Fw kc rho Deltab phis
          = (Step02_cw N B etaw * (B : ℝ)) * Step02_Fw kc rho Deltab phis := by ring
      _ = (Step02_kw N B etaw * Real.sqrt (B : ℝ)) * Step02_Fw kc rho Deltab phis := by rw [hcw_scale]
      _ = Step02_kw N B etaw * Real.sqrt (B : ℝ) * Step02_Fw kc rho Deltab phis := by ring
  · calc
      Step02_cpi M B etapi * (B : ℝ) * Step02_Fpi sig_pi ka rho Deltab Ract psis
          = (Step02_cpi M B etapi * (B : ℝ)) * Step02_Fpi sig_pi ka rho Deltab Ract psis := by ring
      _ = (Step02_kpi M B etapi * Real.sqrt (B : ℝ)) * Step02_Fpi sig_pi ka rho Deltab Ract psis := by rw [hcpi_scale]
      _ = Step02_kpi M B etapi * Real.sqrt (B : ℝ) * Step02_Fpi sig_pi ka rho Deltab Ract psis := by ring
  · have hdiv : force_pi sig_pi rho Deltab Ract * sig_pi ^ 2 = rho * Deltab * Ract := by
      unfold force_pi
      exact div_mul_cancel₀ (a := rho * Deltab * Ract) (b := sig_pi ^ 2) hsig2
    calc
      ka * force_pi sig_pi rho Deltab Ract * psis * sig_pi ^ 2
          = ka * (force_pi sig_pi rho Deltab Ract * sig_pi ^ 2) * psis := by ring
      _ = ka * (rho * Deltab * Ract) * psis := by rw [hdiv]
      _ = ka * rho * Deltab * Ract * psis := by ring

end V0094Cert
