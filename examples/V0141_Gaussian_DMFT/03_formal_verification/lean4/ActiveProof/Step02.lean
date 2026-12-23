import DMFTFoundations

noncomputable section

namespace V0141Cert

open DMFTFoundations

theorem v0141_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hB : 0 < B)
    (gamma sig_pi eta_w eta_pi fstar rho Delta a_pi m_pi : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (Theta0 : Param3) (Traj1 : Param3 → Param3)
    (Traj2 : Param3 → Param3 → Param3)
    (Obs : Param3 → Param3 → Param3 → ℝ) :
    (dirac_eval Theta0 (fun x1 =>
        dirac_eval (Traj1 x1) (fun x2 =>
          dirac_eval (Traj2 x1 x2) (fun x3 => Obs x1 x2 x3)))
      = Obs Theta0 (Traj1 Theta0) (Traj2 Theta0 (Traj1 Theta0))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta (a_pi - m_pi)
      = rho * Delta * a_pi / (sig_pi ^ 2) - rho * Delta * m_pi / (sig_pi ^ 2)) ∧
    (sumN N (fun j =>
        (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          (fstar * rho * Delta * (phi s) j))
      = (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) * (fstar * rho * Delta) *
          sumN N (phi s)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          force_pi sig_pi rho Delta (a_pi - m_pi)
      = (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          (rho * Delta * a_pi / (sig_pi ^ 2) - rho * Delta * m_pi / (sig_pi ^ 2))) := by
  refine ⟨?_, ?_⟩
  · rw [eq06_dirac_embedding_elimination Theta0 Traj1
        (fun x1 x2 => dirac_eval (Traj2 x1 x2) (fun x3 => Obs x1 x2 x3))]
    unfold dirac_eval
    rfl
  · refine ⟨?_, ?_⟩
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · refine ⟨?_, ?_⟩
      · unfold force_pi
        rw [mul_sub, sub_div]
      · refine ⟨?_, ?_⟩
        · calc
            sumN N (fun j =>
                (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
                  (fstar * rho * Delta * (phi s) j))
                = (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
                    sumN N (fun j => fstar * rho * Delta * (phi s) j) := by
                  exact sumN_scale_l N (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
                    (fun j => fstar * rho * Delta * (phi s) j)
            _ = (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
                    (fstar * rho * Delta * sumN N (phi s)) := by
                  rw [sumN_scale_l N (fstar * rho * Delta) (phi s)]
            _ = (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
                    (fstar * rho * Delta) * sumN N (phi s) := by
                  ring
        · have hforce : force_pi sig_pi rho Delta (a_pi - m_pi) =
                rho * Delta * a_pi / (sig_pi ^ 2) -
                  rho * Delta * m_pi / (sig_pi ^ 2) := by
              unfold force_pi
              rw [mul_sub, sub_div]
          exact congrArg (fun t => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * t) hforce

end V0141Cert
