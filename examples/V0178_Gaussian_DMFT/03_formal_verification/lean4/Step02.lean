import DMFTFoundations

noncomputable section

namespace V0178Cert

open DMFTFoundations

def step02_force_eta (i_n gamma rho f_eta f_eta_next : ℝ) : ℝ :=
  i_n + gamma * rho * f_eta - f_eta_next

def step02_f_eta (M : ℕ) (eta psi : Vec) : ℝ :=
  1 + dot M eta psi / Real.sqrt (M : ℝ)

theorem v0178_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (X : Param4) (w_R : Vec) (sB : ℝ)
    (phi : ℕ → Vec) (psi_s psi_next : Vec)
    (gamma eta_mu eta_w eta_pi eta_f rho Delta R_act sig_pi i_n : ℝ)
    (s s_next : ℕ) (t1 : ℕ) (t2 : ℕ → ℝ) (G : ℕ → ℝ → ℝ)
    (hsB_pos : 0 < sB) (hB_sq : (B : ℝ) = sB ^ 2) (hN : 0 < N) :
    dirac_eval t1 (fun y1 => dirac_eval (t2 y1) (fun y2 => G y1 y2))
      = G t1 (t2 t1) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi X.p4_w s_next -
        proj_V N phi X.p4_w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - X.p4_w j) (phi s) +
            gamma * dot N X.p4_w (phi s_next))) ∧
    (eta_w / (sB * Real.sqrt (N : ℝ))
      = sB * (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))) ∧
    ((eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
        (rho * Delta * proj_V N phi X.p4_w s)
      = eta_w * (rho * Delta * proj_V N phi X.p4_w s) /
          ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (sumN M (fun j => eta_mu * (X.p4_pi j - X.p4_mu j))
      = eta_mu * (sumN M X.p4_pi - sumN M X.p4_mu)) ∧
    ((eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        force_pi sig_pi rho Delta R_act
      = eta_pi * (rho * Delta * R_act) /
          ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    ((eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        step02_force_eta i_n gamma rho
          (step02_f_eta M X.p4_aux psi_s)
          (step02_f_eta M X.p4_aux psi_next)
      = eta_f * (i_n + gamma * rho * step02_f_eta M X.p4_aux psi_s -
            step02_f_eta M X.p4_aux psi_next) /
          ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNpos
  have hNmul : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt hN0
  have hsqrtN : Real.sqrt (N : ℝ) ≠ 0 := by
    intro hz
    have hNz : (N : ℝ) = 0 := by
      calc
        (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := hNmul.symm
        _ = 0 * 0 := by rw [hz]
        _ = 0 := by ring
    linarith
  have hsB : sB ≠ 0 := ne_of_gt hsB_pos
  have hsB2 : sB ^ 2 ≠ 0 := pow_ne_zero 2 hsB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact eq06_dirac_embedding_elimination t1 t2 G
  · exact eq03_v0001_td_residual_decomp N gamma phi X.p4_w w_R s s_next
  · rw [hB_sq]
    field_simp [hsB, hsB2, hsqrtN] <;> ring
  · exact div_mul_eq_mul_div eta_w
      ((B : ℝ) * Real.sqrt (N : ℝ))
      (rho * Delta * proj_V N phi X.p4_w s)
  · calc
      sumN M (fun j => eta_mu * (X.p4_pi j - X.p4_mu j))
          = eta_mu * sumN M (fun j => X.p4_pi j - X.p4_mu j) := by
            exact sumN_scale_l M eta_mu
              (fun j => X.p4_pi j - X.p4_mu j)
      _ = eta_mu * (sumN M X.p4_pi - sumN M X.p4_mu) := by
            rw [sumN_minus M X.p4_pi X.p4_mu]
  · unfold force_pi
    exact div_mul_div_comm eta_pi
      ((B : ℝ) * Real.sqrt (M : ℝ))
      (rho * Delta * R_act) (sig_pi ^ 2)
  · unfold step02_force_eta
    exact div_mul_eq_mul_div eta_f
      ((B : ℝ) * Real.sqrt (M : ℝ))
      (i_n + gamma * rho * step02_f_eta M X.p4_aux psi_s -
        step02_f_eta M X.p4_aux psi_next)

end V0178Cert
