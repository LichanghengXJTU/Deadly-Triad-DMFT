import DMFTFoundations

noncomputable section

namespace V0207Cert

open DMFTFoundations

theorem v0207_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi eta_w eta_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (rho Delta R_act phis psis : ℝ)
    (sB sN sM : ℝ) (hsB : sB ≠ 0) (hsN : sN ≠ 0) (hsM : sM ≠ 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)))
    ∧
    ((eta_w / (sB * sN)) * (rho * Delta * phis)
        + (eta_pi / ((sB ^ 2) * sM)) *
            (force_pi sig_pi rho Delta R_act * psis)
      = sB * (eta_w / ((sB ^ 2) * sN)) *
            (rho * Delta * phis)
        + (eta_pi / ((sB ^ 2) * sM)) *
            (force_pi sig_pi rho Delta R_act * psis)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2
      (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · have hsB2 : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB
    have hsBsN : sB * sN ≠ 0 := mul_ne_zero hsB hsN
    have hsB2sN : sB ^ 2 * sN ≠ 0 := mul_ne_zero hsB2 hsN
    have hcoef :
        eta_w / (sB * sN) * (rho * Delta * phis)
          = sB * (eta_w / (sB ^ 2 * sN)) * (rho * Delta * phis) := by
      field_simp [hsB, hsN, hsB2, hsBsN, hsB2sN]
      ring
    rw [hcoef]

end V0207Cert
