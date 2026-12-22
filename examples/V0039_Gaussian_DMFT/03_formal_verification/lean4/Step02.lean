import DMFTFoundations

noncomputable section

namespace V0039Cert

open DMFTFoundations

theorem v0039_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi : ℝ)
    (phi : ℕ → Vec)
    (p : Param4)
    (w_R : Vec)
    (s s_next : ℕ)
    (Y1 Y2 Y3 : Type)
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (vN vM : Vec)
    (phi_b psi_b psi_next_b : ℕ → Vec)
    (rho_b f_eta_b f_eta_next_b f_star_b Delta_b R_b istar_b : ℕ → ℝ)
    (eta_w eta_pi eta_f : ℝ) :
    (dirac_eval t1
      (fun y1 => dirac_eval (t2 y1)
        (fun y2 => dirac_eval (t3 y1 y2)
          (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 t1 (t2 t1)))
    ∧
    (proj_V N phi w_R s + gamma * proj_V N phi p.p4_w s_next -
        proj_V N phi p.p4_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - p.p4_w j) (phi s) +
            gamma * dot N p.p4_w (phi s_next)))
    ∧
    (dot N
        (fun j => (eta_w / (B * Real.sqrt (N : ℝ))) *
          sumN B (fun b =>
            (f_eta_b b * rho_b b * Delta_b b) * phi_b b j)) vN
      = (eta_w / (B * Real.sqrt (N : ℝ))) *
          sumN B (fun b =>
            (f_eta_b b * rho_b b * Delta_b b) * dot N (phi_b b) vN))
    ∧
    (dot M
        (fun j => (eta_pi / (B * Real.sqrt (M : ℝ))) *
          sumN B (fun b =>
            (f_star_b b * force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) *
              psi_b b j)) vM
      = (eta_pi / (B * Real.sqrt (M : ℝ))) *
          sumN B (fun b =>
            (f_star_b b * force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) *
              dot M (psi_b b) vM))
    ∧
    (dot M
        (fun j => (eta_f / (B * Real.sqrt (M : ℝ))) *
          sumN B (fun b =>
            (istar_b b + gamma * rho_b b * f_eta_b b - f_eta_next_b b) *
              psi_next_b b j)) vM
      = (eta_f / (B * Real.sqrt (M : ℝ))) *
          sumN B (fun b =>
            (istar_b b + gamma * rho_b b * f_eta_b b - f_eta_next_b b) *
              dot M (psi_next_b b) vM))
    ∧
    (dot N (fun _ : ℕ => (0 : ℝ)) vN = 0) := by
  have hdot_batch :
      ∀ (D K : ℕ) (A : ℕ → ℝ) (chi : ℕ → Vec) (u : Vec),
        dot D (fun j => sumN K (fun b => A b * chi b j)) u
          = sumN K (fun b => A b * dot D (chi b) u) := by
    intro D K A chi u
    change sumN D (fun j =>
        (sumN K (fun b => A b * chi b j)) * u j)
      = sumN K (fun b => A b * dot D (chi b) u)
    calc
      sumN D (fun j => (sumN K (fun b => A b * chi b j)) * u j)
          = sumN D (fun j => sumN K (fun b => (A b * chi b j) * u j)) := by
            apply sumN_ext D
            intro j hj
            exact (sumN_scale_r K (u j) (fun b => A b * chi b j)).symm
      _ = sumN K (fun b => sumN D (fun j => (A b * chi b j) * u j)) := by
            exact sumN_comm D K (fun j b => (A b * chi b j) * u j)
      _ = sumN K (fun b => A b * dot D (chi b) u) := by
            apply sumN_ext K
            intro b hb
            simpa [dot] using dot_scale_l D (A b) (chi b) u
  constructor
  · have h_nested :
        dirac_eval t1
          (fun y1 => dirac_eval (t2 y1)
            (fun y2 => dirac_eval (t3 y1 y2)
              (fun y3 => G y1 y2 y3)))
          = dirac_eval (t3 t1 (t2 t1))
              (fun y3 => G t1 (t2 t1) y3) := by
      exact eq06_dirac_embedding_elimination t1 t2
        (fun y1 y2 => dirac_eval (t3 y1 y2)
          (fun y3 => G y1 y2 y3))
    simpa [dirac_eval] using h_nested
  constructor
  · exact eq03_v0001_td_residual_decomp N gamma phi p.p4_w w_R s s_next
  constructor
  · calc
      dot N
          (fun j => (eta_w / (B * Real.sqrt (N : ℝ))) *
            sumN B (fun b =>
              (f_eta_b b * rho_b b * Delta_b b) * phi_b b j)) vN
          = (eta_w / (B * Real.sqrt (N : ℝ))) *
              dot N
                (fun j => sumN B (fun b =>
                  (f_eta_b b * rho_b b * Delta_b b) * phi_b b j)) vN := by
            exact dot_scale_l N (eta_w / (B * Real.sqrt (N : ℝ)))
              (fun j => sumN B (fun b =>
                (f_eta_b b * rho_b b * Delta_b b) * phi_b b j)) vN
      _ = (eta_w / (B * Real.sqrt (N : ℝ))) *
            sumN B (fun b =>
              (f_eta_b b * rho_b b * Delta_b b) * dot N (phi_b b) vN) := by
            rw [hdot_batch N B
              (fun b => f_eta_b b * rho_b b * Delta_b b) phi_b vN]
  constructor
  · calc
      dot M
          (fun j => (eta_pi / (B * Real.sqrt (M : ℝ))) *
            sumN B (fun b =>
              (f_star_b b * force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) *
                psi_b b j)) vM
          = (eta_pi / (B * Real.sqrt (M : ℝ))) *
              dot M
                (fun j => sumN B (fun b =>
                  (f_star_b b * force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) *
                    psi_b b j)) vM := by
            exact dot_scale_l M (eta_pi / (B * Real.sqrt (M : ℝ)))
              (fun j => sumN B (fun b =>
                (f_star_b b * force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) *
                  psi_b b j)) vM
      _ = (eta_pi / (B * Real.sqrt (M : ℝ))) *
            sumN B (fun b =>
              (f_star_b b * force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) *
                dot M (psi_b b) vM) := by
            rw [hdot_batch M B
              (fun b => f_star_b b * force_pi sig_pi (rho_b b) (Delta_b b) (R_b b))
              psi_b vM]
  constructor
  · calc
      dot M
          (fun j => (eta_f / (B * Real.sqrt (M : ℝ))) *
            sumN B (fun b =>
              (istar_b b + gamma * rho_b b * f_eta_b b - f_eta_next_b b) *
                psi_next_b b j)) vM
          = (eta_f / (B * Real.sqrt (M : ℝ))) *
              dot M
                (fun j => sumN B (fun b =>
                  (istar_b b + gamma * rho_b b * f_eta_b b - f_eta_next_b b) *
                    psi_next_b b j)) vM := by
            exact dot_scale_l M (eta_f / (B * Real.sqrt (M : ℝ)))
              (fun j => sumN B (fun b =>
                (istar_b b + gamma * rho_b b * f_eta_b b - f_eta_next_b b) *
                  psi_next_b b j)) vM
      _ = (eta_f / (B * Real.sqrt (M : ℝ))) *
            sumN B (fun b =>
              (istar_b b + gamma * rho_b b * f_eta_b b - f_eta_next_b b) *
                dot M (psi_next_b b) vM) := by
            rw [hdot_batch M B
              (fun b => istar_b b + gamma * rho_b b * f_eta_b b - f_eta_next_b b)
              psi_next_b vM]
  · exact dot_zero_l N vN

end V0039Cert
