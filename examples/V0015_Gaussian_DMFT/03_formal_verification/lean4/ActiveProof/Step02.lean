import DMFTFoundations

noncomputable section

namespace V0015Cert

open DMFTFoundations

def Step02_cw (eta_w : ℝ) (B N : ℕ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (eta_pi : ℝ) (B M : ℕ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_ceta (eta_f : ℝ) (B M : ℕ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_eta_kernel (i_sp gamma rho f_s f_sp : ℝ) : ℝ :=
  i_sp + gamma * rho * f_s - f_sp

theorem v0015_step02_dirac_embedding_and_td_decomp
    (B N M : ℕ)
    (gamma eta_w eta_pi eta_f sig_pi rho Delta R_act : ℝ)
    (k_c k_a i_sp f_s f_sp phi_comp psi_comp psi_sp r_val : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (p0 : Param4) (T1 T2 : Param4 → Param4)
    (G : Param4 → Param4 → Param4 → ℝ) :
    (dirac_eval p0 (fun p1 =>
      dirac_eval (T1 p1) (fun p2 =>
        dirac_eval (T2 p2) (fun p3 => G p1 p2 p3))) =
      G p0 (T1 p0) (T2 (T1 p0))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (r_val + gamma * proj_V N phi w s_next - proj_V N phi w s =
      r_val + (Real.sqrt (N : ℝ))⁻¹ *
        (gamma * dot N w (phi s_next) - dot N w (phi s))) ∧
    (Step02_cw eta_w B N * k_c * rho * Delta * phi_comp =
      eta_w * k_c * rho * Delta * phi_comp /
        ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (Step02_cpi eta_pi B M * k_a * force_pi sig_pi rho Delta R_act * psi_comp =
      eta_pi * k_a * rho * Delta * R_act * psi_comp /
        ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    (Step02_ceta eta_f B M *
        Step02_eta_kernel i_sp gamma rho f_s f_sp * psi_sp =
      eta_f * (i_sp + gamma * rho * f_s - f_sp) * psi_sp /
        ((B : ℝ) * Real.sqrt (M : ℝ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval p0 (fun p1 =>
          dirac_eval (T1 p1) (fun p2 =>
            dirac_eval (T2 p2) (fun p3 => G p1 p2 p3)))
          = dirac_eval (T2 (T1 p0))
              (fun p3 => G p0 (T1 p0) p3) := by
            exact eq06_dirac_embedding_elimination p0 T1
              (fun y1 y2 => dirac_eval (T2 y2) (fun y3 => G y1 y2 y3))
      _ = G p0 (T1 p0) (T2 (T1 p0)) := rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold proj_V
    ring_nf
  · unfold Step02_cw
    ring_nf
  · unfold Step02_cpi force_pi
    ring_nf
  · unfold Step02_ceta Step02_eta_kernel
    ring_nf

end V0015Cert
