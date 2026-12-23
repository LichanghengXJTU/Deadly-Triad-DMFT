import DMFTFoundations

noncomputable section

namespace V0156Cert
open DMFTFoundations

theorem v0156_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi eta_mu kc ka rho Delta R_act : ℝ)
    (phi : ℕ → Vec)
    (P : Param3)
    (w_R v : Vec)
    (s s_next : ℕ)
    (Y1 Y2 Y3 : Type)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p_w s_next -
        proj_V N phi P.p_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p_w j) (phi s) +
          gamma * dot N P.p_w (phi s_next))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (kc * rho * Delta * dot N P.p_w v) =
      ((eta_w * kc) / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (rho * Delta * dot N P.p_w v)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        (ka * force_pi sig_pi rho Delta R_act * dot M P.p_pi v) =
      ((eta_pi * ka) / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        ((rho * Delta * R_act / sig_pi ^ 2) * dot M P.p_pi v)) ∧
    (dot M (fun j => eta_mu * (P.p_pi j - P.p_mu j)) v =
      eta_mu * (dot M P.p_pi v - dot M P.p_mu v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1))
              (fun y3 => G t1 (t2 t1) y3) :=
            eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 =>
                dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 t1 (t2 t1)) := by
            rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p_w w_R s s_next
  · ring
  · unfold force_pi
    ring
  · rw [dot_scale_l M eta_mu (fun j => P.p_pi j - P.p_mu j) v]
    rw [dot_sub_l M P.p_pi P.p_mu v]

end V0156Cert
