import DMFTFoundations

noncomputable section

namespace V0202Cert

open DMFTFoundations

theorem v0202_step02_dirac_embedding_and_td_decomp
    (N M : ℕ)
    (sig_pi rho Delta R_act gamma : ℝ)
    (c_w c_pi c_eta k_c k_a f_eta f_eta_next i_state : ℝ)
    (phi psi : ℕ → Vec)
    (P : Param4) (w_R : Vec) (s s_next : ℕ) :
    (dirac_eval s (fun n =>
        dirac_eval s_next (fun sp =>
          c_w * k_c * proj_V N phi w_R n +
          c_pi * k_a * force_pi sig_pi rho Delta R_act +
          c_eta * (i_state + gamma * rho * f_eta - f_eta_next) *
            proj_V M psi P.p4_aux sp)))
      = c_w * k_c * proj_V N phi w_R s +
        c_pi * k_a * force_pi sig_pi rho Delta R_act +
        c_eta * (i_state + gamma * rho * f_eta - f_eta_next) *
          proj_V M psi P.p4_aux s_next ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next -
        proj_V N phi P.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p4_w j) (phi s) +
          gamma * dot N P.p4_w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act =
        (rho * Delta * R_act) * (1 / sig_pi ^ 2) ∧
      c_pi * k_a * force_pi sig_pi rho Delta R_act =
        c_pi * k_a * (rho * Delta * R_act) * (1 / sig_pi ^ 2)) ∧
    ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s_next) -
        (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s_next) =
      (Real.sqrt (M : ℝ))⁻¹ *
        dot M (fun j => P.p4_pi j - P.p4_mu j) (psi s_next)) ∧
    (c_eta * (i_state + gamma * rho * f_eta - f_eta_next) *
        proj_V M psi P.p4_aux s_next =
      c_eta * (i_state + gamma * rho * f_eta - f_eta_next) *
        ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi s_next))) := by
  apply And.intro
  · exact eq06_dirac_embedding_elimination (Y1 := ℕ) (Y2 := ℕ) s
      (fun _ : ℕ => s_next)
      (fun n sp =>
        c_w * k_c * proj_V N phi w_R n +
        c_pi * k_a * force_pi sig_pi rho Delta R_act +
        c_eta * (i_state + gamma * rho * f_eta - f_eta_next) *
          proj_V M psi P.p4_aux sp)
  · apply And.intro
    · exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s s_next
    · apply And.intro
      · apply And.intro
        · simp only [force_pi, div_eq_mul_inv, one_div, one_mul]
        · have hforce : force_pi sig_pi rho Delta R_act =
              (rho * Delta * R_act) * (1 / sig_pi ^ 2) := by
            simp only [force_pi, div_eq_mul_inv, one_div, one_mul]
          rw [hforce]
          exact (mul_assoc (c_pi * k_a) (rho * Delta * R_act)
            (1 / sig_pi ^ 2)).symm
      · apply And.intro
        · calc
            (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s_next) -
                (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s_next)
              = (Real.sqrt (M : ℝ))⁻¹ *
                  (dot M P.p4_pi (psi s_next) -
                    dot M P.p4_mu (psi s_next)) := by
                  exact (mul_sub ((Real.sqrt (M : ℝ))⁻¹)
                    (dot M P.p4_pi (psi s_next))
                    (dot M P.p4_mu (psi s_next))).symm
            _ = (Real.sqrt (M : ℝ))⁻¹ *
                  dot M (fun j => P.p4_pi j - P.p4_mu j) (psi s_next) := by
                  rw [dot_sub_l]
        · simp only [proj_V]

end V0202Cert
