import DMFTFoundations

noncomputable section

namespace V0245Cert

open DMFTFoundations

theorem v0245_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma eta_pi sig_pi rho delta R_act : ℝ)
    (hSig : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (t2 : ℕ → ℕ) (F : ℕ → ℕ → ℝ) :
    (dirac_eval s (fun y1 => dirac_eval (t2 y1) (fun y2 => F y1 y2)) = F s (t2 s)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho delta R_act * sig_pi ^ 2 = rho * delta * R_act) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        force_pi sig_pi rho delta R_act =
      eta_pi * rho * delta * R_act /
        (((B : ℝ) * Real.sqrt (M : ℝ)) * sig_pi ^ 2)) := by
  constructor
  · exact eq06_dirac_embedding_elimination s t2 F
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  constructor
  · have hS2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hSig
    unfold force_pi
    field_simp [hS2] <;> ring
  · have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hMs : Real.sqrt (M : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hMpos)
    have hD : ((B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 :=
      mul_ne_zero (ne_of_gt hBpos) hMs
    have hS2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hSig
    have hDen : (((B : ℝ) * Real.sqrt (M : ℝ)) * sig_pi ^ 2) ≠ 0 :=
      mul_ne_zero hD hS2
    unfold force_pi
    field_simp [hD, hS2, hDen] <;> ring

end V0245Cert
