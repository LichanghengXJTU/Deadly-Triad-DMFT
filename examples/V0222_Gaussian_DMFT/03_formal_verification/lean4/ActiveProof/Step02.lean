import DMFTFoundations

noncomputable section

namespace V0222Cert

open DMFTFoundations

theorem v0222_step02_dirac_embedding_and_td_decomp
    (N B : ℕ)
    (eta_w gamma k0 rho_w Delta_w phiAct : ℝ)
    (sigma_pi fstar rho_pi Delta_pi R_act psiAct : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (hB : (B : ℝ) ≠ 0)
    (hsN : Real.sqrt (N : ℝ) ≠ 0)
    (hsig : sigma_pi ≠ 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (B : ℝ)) *
        (k0 * rho_w * Delta_w * phiAct) =
      eta_w * (k0 * rho_w * Delta_w * phiAct) / Real.sqrt (N : ℝ)) ∧
    (fstar * psiAct * force_pi sigma_pi rho_pi Delta_pi R_act =
      fstar * rho_pi * Delta_pi * R_act * psiAct / (sigma_pi ^ 2)) := by
  constructor
  · exact eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · field_simp [hB, hsN] <;> ring
      · dsimp only [force_pi]
        have hsig2 : sigma_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
        field_simp [hsig2] <;> ring

end V0222Cert
