import DMFTFoundations

noncomputable section

namespace V0107Cert

open DMFTFoundations

def Step02_f_eta (M : ℕ) (psi : ℕ → Vec) (eta : Vec) (s : ℕ) : ℝ :=
  1 + proj_V M psi eta s

def Step02_F_eta (M : ℕ) (psi : ℕ → Vec) (eta : Vec)
    (i_term gamma rho : ℝ) (s s_next : ℕ) : ℝ :=
  i_term + gamma * rho * Step02_f_eta M psi eta s
    - Step02_f_eta M psi eta s_next

def Step02_F_w_scalar (rho kc Delta : ℝ) (phi_s : Vec) (j : ℕ) : ℝ :=
  rho * kc * Delta * phi_s j

def Step02_c_w (eta_w : ℝ) (B N : ℕ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

theorem v0107_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi rho Delta R_act i_term eta_w ka kc : ℝ)
    (phi psi : ℕ → Vec)
    (w w_R eta : Vec)
    (s s_next xs : ℕ)
    (f2 : ℕ → ℕ) (f3 : ℕ → ℕ → ℝ)
    (hsp : sig_pi ≠ 0) :
    (dirac_eval xs (fun y1 =>
        dirac_eval (f2 y1) (fun y2 =>
          dirac_eval (f3 y1 y2)
            (fun y3 => (y1 : ℝ) + (y2 : ℝ) + y3)))
      = (xs : ℝ) + (f2 xs : ℝ) + f3 xs (f2 xs))
    ∧ (proj_V N phi w_R s + gamma * proj_V N phi w s_next
          - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s)
            + gamma * dot N w (phi s_next)))
    ∧ (Step02_c_w eta_w B N *
          sumN N (fun j => Step02_F_w_scalar rho kc Delta (phi s) j)
        = Step02_c_w eta_w B N *
            (rho * kc * Delta * sumN N (phi s)))
    ∧ (sig_pi ^ 2 * (ka * force_pi sig_pi rho Delta R_act)
        = ka * rho * Delta * R_act)
    ∧ (Step02_F_eta M psi eta i_term gamma rho s s_next
          + Step02_f_eta M psi eta s_next - i_term
        = gamma * rho * Step02_f_eta M psi eta s) := by
  constructor
  · calc
      dirac_eval xs (fun y1 =>
          dirac_eval (f2 y1) (fun y2 =>
            dirac_eval (f3 y1 y2)
              (fun y3 => (y1 : ℝ) + (y2 : ℝ) + y3)))
          = dirac_eval (f3 xs (f2 xs))
              (fun y3 => (xs : ℝ) + (f2 xs : ℝ) + y3) :=
            eq06_dirac_embedding_elimination xs f2
              (fun y1 y2 => dirac_eval (f3 y1 y2)
                (fun y3 => (y1 : ℝ) + (y2 : ℝ) + y3))
      _ = (xs : ℝ) + (f2 xs : ℝ) + f3 xs (f2 xs) := by
            rfl
  · constructor
    · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
    · constructor
      · unfold Step02_F_w_scalar
        exact congrArg (fun t => Step02_c_w eta_w B N * t)
          (sumN_scale_l N (rho * kc * Delta) (phi s))
      · constructor
        · have hsq : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsp
          unfold force_pi
          rw [div_eq_mul_inv]
          calc
            sig_pi ^ 2 * (ka * (rho * Delta * R_act * (sig_pi ^ 2)⁻¹))
                = (sig_pi ^ 2 * (sig_pi ^ 2)⁻¹)
                    * (ka * rho * Delta * R_act) := by
                  ring
            _ = 1 * (ka * rho * Delta * R_act) := by
                  rw [mul_inv_cancel₀ hsq]
            _ = ka * rho * Delta * R_act := by
                  rw [one_mul]
        · unfold Step02_F_eta
          ring

end V0107Cert

end
