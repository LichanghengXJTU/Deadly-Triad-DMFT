import DMFTFoundations

noncomputable section

namespace V0068Cert

open DMFTFoundations

theorem v0068_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma sig_pi eta_w eta_pi rho Delta b_mu a_val : ℝ)
    (hsig : sig_pi ≠ 0)
    (hrho0 : 0 < rho) (hrho4 : rho ≤ (4 : ℝ) / 3)
    (w w_R theta_pi theta_mu : Vec)
    (psi : ℕ → Vec) (s s_next : ℕ)
    (Y1 Y2 Y3 : Type)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (sB : ℝ) (hsB_sq : sB ^ 2 = (B : ℝ)) :
    (dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 (t2 t1))) ∧
    (proj_V N psi w_R s + gamma * proj_V N psi w s_next - proj_V N psi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (psi s) +
          gamma * dot N w (psi s_next))) ∧
    (sig_pi ^ 2 * force_pi sig_pi rho Delta (a_val - proj_V M psi theta_pi s) =
      rho * Delta * (a_val - proj_V M psi theta_pi s)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ) *
        force_pi sig_pi rho Delta (a_val - proj_V M psi theta_pi s) =
      (sB * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
        (sB * force_pi sig_pi rho Delta (a_val - proj_V M psi theta_pi s))) ∧
    ((b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M theta_mu (psi s)) -
        ((Real.sqrt (M : ℝ))⁻¹ * dot M theta_pi (psi s)) =
      b_mu + (Real.sqrt (M : ℝ))⁻¹ *
        dot M (fun j => theta_mu j - theta_pi j) (psi s)) ∧
    (0 < rho ∧ rho ≤ (4 : ℝ) / 3) := by
  have hdirac :
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))) =
        G t1 (t2 t1) (t3 (t2 t1)) := by
    calc
      dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
            exact eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 => dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 (t2 t1)) := by
            exact rfl
  have htd :
      proj_V N psi w_R s + gamma * proj_V N psi w s_next - proj_V N psi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (psi s) +
            gamma * dot N w (psi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma psi w w_R s s_next
  have hs2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsig
  have hforce :
      sig_pi ^ 2 * force_pi sig_pi rho Delta (a_val - proj_V M psi theta_pi s) =
        rho * Delta * (a_val - proj_V M psi theta_pi s) := by
    unfold force_pi
    field_simp [hs2]
  have hfac (c F : ℝ) :
      c * (B : ℝ) * F = (sB * c) * (sB * F) := by
    have hsB_mul : sB * sB = (B : ℝ) := by
      calc
        sB * sB = sB ^ 2 := by ring
        _ = (B : ℝ) := hsB_sq
    calc
      c * (B : ℝ) * F = c * (sB * sB) * F := by rw [← hsB_mul]
      _ = (sB * c) * (sB * F) := by ring
  have hactor :
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * (B : ℝ) *
          force_pi sig_pi rho Delta (a_val - proj_V M psi theta_pi s) =
        (sB * (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))) *
          (sB * force_pi sig_pi rho Delta (a_val - proj_V M psi theta_pi s)) := by
    exact hfac
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
      (force_pi sig_pi rho Delta (a_val - proj_V M psi theta_pi s))
  have hsub :
      dot M (fun j => theta_mu j - theta_pi j) (psi s) =
        dot M theta_mu (psi s) - dot M theta_pi (psi s) := by
    exact dot_sub_l M theta_mu theta_pi (psi s)
  have htau :
      (b_mu + (Real.sqrt (M : ℝ))⁻¹ * dot M theta_mu (psi s)) -
          ((Real.sqrt (M : ℝ))⁻¹ * dot M theta_pi (psi s)) =
        b_mu + (Real.sqrt (M : ℝ))⁻¹ *
          dot M (fun j => theta_mu j - theta_pi j) (psi s) := by
    rw [hsub]
    ring
  have hrhob : 0 < rho ∧ rho ≤ (4 : ℝ) / 3 := ⟨hrho0, hrho4⟩
  exact ⟨hdirac, htd, hforce, hactor, htau, hrhob⟩

end V0068Cert
