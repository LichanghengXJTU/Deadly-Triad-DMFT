import DMFTFoundations

noncomputable section

namespace V0212Cert

open DMFTFoundations

theorem v0212_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type*} (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (N M B : ℕ) (gamma sig_pi eta_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho Delta R_act : ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hSqrtM : Real.sqrt (M : ℝ) ≠ 0)
    (hsig : sig_pi ≠ 0) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (((B : ℝ) * Real.sqrt (M : ℝ))⁻¹ * (eta_pi * force_pi sig_pi rho Delta R_act) =
      eta_pi * rho * Delta * R_act /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · unfold force_pi
      have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
      field_simp [hB, hSqrtM, hsig2]
      ring

end V0212Cert
