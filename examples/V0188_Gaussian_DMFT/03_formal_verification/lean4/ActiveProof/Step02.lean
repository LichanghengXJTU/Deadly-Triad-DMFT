import DMFTFoundations

noncomputable section

namespace V0188Cert

open DMFTFoundations

def Step02_cw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (B M : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_ceta (B M : ℕ) (eta_f : ℝ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_learned_residual (a m : ℝ) : ℝ := a - m

def Step02_mu_force_vec (eta_mu : ℝ) (theta_pi theta_mu : Vec) : Vec :=
  fun j => eta_mu * (theta_pi j - theta_mu j)

theorem v0188_step02_dirac_embedding_and_td_decomp
    (Y1 Y2 Y3 Y4 : Type*)
    (x1 : Y1) (f2 : Y1 → Y2) (f3 : Y1 → Y2 → Y3)
    (f4 : Y1 → Y2 → Y3 → Y4) (G : Y1 → Y2 → Y3 → Y4 → ℝ)
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (eta_w eta_pi eta_f eta_mu sig_pi rho Delta R_act a m_pi : ℝ)
    (hsigpi : 0 < sig_pi)
    (theta_pi theta_mu : Vec)
    (fw fpi feta : ℕ → ℝ) :
    (dirac_eval x1 (fun y1 =>
      dirac_eval (f2 y1) (fun y2 =>
        dirac_eval (f3 y1 y2) (fun y3 =>
          dirac_eval (f4 y1 y2 y3) (fun y4 => G y1 y2 y3 y4)))) =
      G x1 (f2 x1) (f3 x1 (f2 x1))
        (f4 x1 (f2 x1) (f3 x1 (f2 x1)))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (sumN B (fun b => Step02_cw B N eta_w * fw b) =
      Step02_cw B N eta_w * sumN B fw) ∧
    (sumN B (fun b => Step02_cpi B M eta_pi * fpi b) =
      Step02_cpi B M eta_pi * sumN B fpi) ∧
    (sumN B (fun b => Step02_ceta B M eta_f * feta b) =
      Step02_ceta B M eta_f * sumN B feta) ∧
    (force_pi sig_pi rho Delta R_act * sig_pi ^ 2 = rho * Delta * R_act) ∧
    (Step02_learned_residual a m_pi + m_pi = a) ∧
    (Step02_mu_force_vec eta_mu theta_pi theta_mu =
      fun j => eta_mu * theta_pi j - eta_mu * theta_mu j) := by
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hsigpi)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := eq06_dirac_embedding_elimination (Y1 := Y1) (Y2 := Y2)
      x1 f2 (fun y1 y2 => dirac_eval (f3 y1 y2) (fun y3 =>
        dirac_eval (f4 y1 y2 y3) (fun y4 => G y1 y2 y3 y4)))
    have h2 := eq06_dirac_embedding_elimination (Y1 := Y3) (Y2 := Y4)
      (f3 x1 (f2 x1))
      (fun y3 => f4 x1 (f2 x1) y3)
      (fun y3 y4 => G x1 (f2 x1) y3 y4)
    exact Eq.trans h1 h2
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · exact sumN_scale_l B (Step02_cw B N eta_w) fw
  · exact sumN_scale_l B (Step02_cpi B M eta_pi) fpi
  · exact sumN_scale_l B (Step02_ceta B M eta_f) feta
  · unfold force_pi
    field_simp [hsig2]
  · unfold Step02_learned_residual
    ring
  · funext j
    unfold Step02_mu_force_vec
    ring

end V0188Cert

end
