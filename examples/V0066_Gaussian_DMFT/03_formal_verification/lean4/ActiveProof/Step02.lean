import DMFTFoundations

noncomputable section

namespace V0066Cert

open DMFTFoundations

theorem v0066_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 : Type}
    (N M B : ℕ)
    (sig_pi gamma eta_w eta_pi eta_f : ℝ)
    (k_c k_a rho Delta R_act feta feta_prime i_sp : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec)
    (s s_next : ℕ)
    (t1 : Y1) (t2 : Y1 → Y2) (G : Y1 → Y2 → ℝ)
    (sB sN : ℝ)
    (hsB : sB ≠ 0) (hsN : sN ≠ 0) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2)) = G t1 (t2 t1) ∧
    proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next)) ∧
    sB * (eta_w / (sB ^ 2 * sN)) = eta_w / (sB * sN) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (rho * feta * Delta * R_act / sig_pi ^ 2) =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * feta *
        force_pi sig_pi rho Delta R_act) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (i_sp + gamma * rho * k_a - feta_prime) =
      (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) * i_sp +
        (eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (gamma * rho * k_a - feta_prime)) := by
  have hsB2 : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB
  have hden1 : sB ^ 2 * sN ≠ 0 := mul_ne_zero hsB2 hsN
  have hden2 : sB * sN ≠ 0 := mul_ne_zero hsB hsN
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · field_simp [hden1, hden2]
    ring_nf
  · unfold force_pi
    ring_nf
  · ring

end V0066Cert
