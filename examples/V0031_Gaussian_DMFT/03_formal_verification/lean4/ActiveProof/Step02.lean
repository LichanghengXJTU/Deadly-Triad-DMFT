import DMFTFoundations

noncomputable section

namespace V0031Cert

open DMFTFoundations

def Step02_cw (B N : ℕ) (eta_w : ℝ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (B M : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_ceta (B M : ℕ) (eta_f : ℝ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

theorem v0031_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ)
    (gamma eta_w eta_pi eta_f : ℝ)
    (sig_pi rho_actor Delta_actor R_act : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (eta psi psip : Vec) (psi_actor psip_actor : ℝ)
    (kc rho_b Delta_b TD_b : ℕ → ℝ)
    (ips : ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (sumN B (fun b => Step02_cw B N eta_w *
        (kc b * rho_b b * Delta_b b * TD_b b))
      = Step02_cw B N eta_w *
        sumN B (fun b => kc b * rho_b b * Delta_b b * TD_b b)) ∧
    (Step02_cpi B M eta_pi *
        (1 + dot M eta psi / Real.sqrt (M : ℝ)) *
        (force_pi sig_pi rho_actor Delta_actor R_act * psi_actor)
      = Step02_cpi B M eta_pi *
          ((rho_actor * Delta_actor * R_act / (sig_pi ^ 2)) * psi_actor) +
        Step02_cpi B M eta_pi *
          (dot M eta psi / Real.sqrt (M : ℝ)) *
          ((rho_actor * Delta_actor * R_act / (sig_pi ^ 2)) * psi_actor)) ∧
    (Step02_ceta B M eta_f *
        (ips + gamma * rho_actor *
            (1 + dot M eta psi / Real.sqrt (M : ℝ)) -
          (1 + dot M eta psip / Real.sqrt (M : ℝ))) *
        psip_actor
      = Step02_ceta B M eta_f *
        ((ips - 1) + gamma * rho_actor +
          gamma * rho_actor *
            (dot M eta psi / Real.sqrt (M : ℝ)) -
          dot M eta psip / Real.sqrt (M : ℝ)) *
        psip_actor) ∧
    (sumN M (fun j => (0 : ℝ) * eta j) = 0) := by
  have hD :
      dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
        = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
    calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
        = dirac_eval (t3 t1 (t2 t1))
            (fun y3 => G t1 (t2 t1) y3) := by
          exact eq06_dirac_embedding_elimination t1 t2
            (fun y1 y2 =>
              dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
          exact rfl
  have hTD :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
        = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hW :
      sumN B (fun b => Step02_cw B N eta_w *
          (kc b * rho_b b * Delta_b b * TD_b b))
        = Step02_cw B N eta_w *
          sumN B (fun b => kc b * rho_b b * Delta_b b * TD_b b) := by
    exact sumN_scale_l B (Step02_cw B N eta_w)
      (fun b => kc b * rho_b b * Delta_b b * TD_b b)
  refine ⟨hD, hTD, hW, ?_, ?_, ?_⟩
  · unfold force_pi
    ring
  · ring
  · have hz :
        sumN M (fun j => (0 : ℝ) * eta j) =
          sumN M (fun _ => (0 : ℝ)) := by
      apply sumN_ext M
      intro j hj
      ring
    rw [hz]
    exact sumN_zero M

end V0031Cert

end
