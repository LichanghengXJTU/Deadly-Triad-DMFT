import DMFTFoundations

noncomputable section

namespace V0083Cert

open DMFTFoundations

theorem v0083_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (gamma : ℝ)
    (sig_pi eta_w eta_pi rho Delta R_act : ℝ)
    (phi psi : ℕ → Vec) (w w_R theta_pi theta_mu theta_mu_next : Vec)
    (s s_next j : ℕ) (a_val : ℝ)
    (Y1 Y2 : Type) (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (hN : (0 : ℝ) < (N : ℝ)) (hM : (0 : ℝ) < (M : ℝ))
    (hB : (0 : ℝ) < (B : ℝ))
    (hsig : sig_pi ≠ 0)
    (hR : R_act = a_val - proj_V M psi theta_pi s)
    (hmu : theta_mu_next = theta_mu) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) =
      G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next -
          proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun i => w_R i - w i) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ) *
          (rho * Delta * phi s j) =
      (eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))) *
          Real.sqrt (B : ℝ) * (rho * Delta * phi s j)) ∧
    (force_pi sig_pi rho Delta R_act * (sig_pi ^ 2) =
      rho * Delta * R_act) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (force_pi sig_pi rho Delta R_act * psi s j) * (sig_pi ^ 2) =
      eta_pi * rho * Delta * R_act * psi s j /
        ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (R_act + proj_V M psi theta_pi s = a_val) ∧
    (proj_V M psi theta_mu_next s = proj_V M psi theta_mu s) := by
  have hdirac := eq06_dirac_embedding_elimination t1 t2 G
  have htd := eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hNsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN
  have hMsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM
  have hBsqrt_pos : 0 < Real.sqrt (B : ℝ) := Real.sqrt_pos.mpr hB
  have hNsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hNsqrt_pos
  have hMsqrt_ne : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt hMsqrt_pos
  have hBsqrt_ne : Real.sqrt (B : ℝ) ≠ 0 := ne_of_gt hBsqrt_pos
  have hBcast_ne : (B : ℝ) ≠ 0 := ne_of_gt hB
  have hdenN : ((B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 :=
    mul_ne_zero hBcast_ne hNsqrt_ne
  have hdenBN : (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) ≠ 0 :=
    mul_ne_zero hBsqrt_ne hNsqrt_ne
  have hdenM : ((B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 :=
    mul_ne_zero hBcast_ne hMsqrt_ne
  have hcw :
      eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) * (B : ℝ) =
        eta_w / Real.sqrt (N : ℝ) := by
    field_simp [hdenN, hNsqrt_ne] <;> ring
  have hkw :
      eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
          Real.sqrt (B : ℝ) =
        eta_w / Real.sqrt (N : ℝ) := by
    field_simp [hdenBN, hNsqrt_ne] <;> ring
  have hcoef :
      eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) * (B : ℝ) =
        eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
          Real.sqrt (B : ℝ) :=
    hcw.trans hkw.symm
  have hbatch := congrArg (fun z : ℝ => z * (rho * Delta * phi s j)) hcoef
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  have hforce :
      force_pi sig_pi rho Delta R_act * (sig_pi ^ 2) =
        rho * Delta * R_act := by
    unfold force_pi
    field_simp [hsig2] <;> ring
  have hactor :
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (force_pi sig_pi rho Delta R_act * psi s j) * (sig_pi ^ 2) =
        eta_pi * rho * Delta * R_act * psi s j /
          ((B : ℝ) * Real.sqrt (M : ℝ)) := by
    unfold force_pi
    field_simp [hsig2, hdenM] <;> ring
  have hres : R_act + proj_V M psi theta_pi s = a_val := by
    rw [hR]
    ring
  have hmu_proj : proj_V M psi theta_mu_next s = proj_V M psi theta_mu s :=
    congrArg (fun z : Vec => proj_V M psi z s) hmu
  constructor
  · exact hdirac
  constructor
  · exact htd
  constructor
  · exact hbatch
  constructor
  · exact hforce
  constructor
  · exact hactor
  constructor
  · exact hres
  · exact hmu_proj

end V0083Cert

end
