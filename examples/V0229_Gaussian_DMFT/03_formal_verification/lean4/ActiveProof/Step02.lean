import DMFTFoundations

noncomputable section
namespace V0229Cert
open DMFTFoundations

def Step02_cw (eta_w : ℝ) (B : ℕ) (N : ℕ) : ℝ :=
  eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))

def Step02_cpi (eta_pi : ℝ) (B : ℕ) (M : ℕ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_ceta (eta_f : ℝ) (B : ℕ) (M : ℕ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

theorem v0229_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (t1 : ℕ) (t2 t3 : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℝ)
    (gamma eta_w eta_pi eta_f : ℝ)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (theta_mu theta_pi : Vec) (psi : ℕ → Vec) (s_eta : ℕ)
    (sig_pi rho kc ka Delta R_act i_cur f_next : ℝ)
    (eta_vec : Vec) (s_eta_next : ℕ)
    (hB : (B : ℝ) ≠ 0)
    (hSN : Real.sqrt (N : ℝ) ≠ 0)
    (hSM : Real.sqrt (M : ℝ) ≠ 0)
    (hSig : sig_pi ≠ 0)
    (hSigSq : sig_pi ^ 2 ≠ 0) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) + gamma * dot N w (phi s_next))) ∧
    (proj_V M psi theta_mu s_eta - proj_V M psi theta_pi s_eta
      = (Real.sqrt (M : ℝ))⁻¹ * dot M (fun j => theta_mu j - theta_pi j) (psi s_eta)) ∧
    (Step02_cpi eta_pi B M * force_pi sig_pi rho Delta R_act
      = eta_pi * rho * Delta * R_act / ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2)) ∧
    (Step02_cw eta_w B N * (rho * kc * Delta)
      = eta_w * rho * kc * Delta / ((B : ℝ) * Real.sqrt (N : ℝ))) ∧
    (Step02_ceta eta_f B M * (i_cur + gamma * rho * ka - f_next)
      = eta_f * (i_cur + gamma * rho * ka - f_next) / ((B : ℝ) * Real.sqrt (M : ℝ))) ∧
    (proj_V M psi eta_vec s_eta_next - proj_V M psi eta_vec s_eta
      = (Real.sqrt (M : ℝ))⁻¹ * dot M eta_vec (fun j => psi s_eta_next j - psi s_eta j))
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
        = dirac_eval (t2 t1) (fun y2 =>
            dirac_eval (t3 y2) (fun y3 => G t1 y2 y3)) := by
          apply eq06_dirac_embedding_elimination
      _ = G t1 (t2 t1) (t3 (t2 t1)) := by
          apply eq06_dirac_embedding_elimination
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold proj_V
    rw [dot_sub_l M theta_mu theta_pi (psi s_eta)]
    ring
  · have hBM : ((B : ℝ) * Real.sqrt (M : ℝ)) ≠ 0 := mul_ne_zero hB hSM
    have hBMsig : ((B : ℝ) * Real.sqrt (M : ℝ) * sig_pi ^ 2) ≠ 0 :=
      mul_ne_zero hBM hSigSq
    unfold Step02_cpi force_pi
    field_simp [hBM, hSig, hSigSq, hB, hSM, hBM, hBM] <;> ring
  · unfold Step02_cw
    ring
  · unfold Step02_ceta
    ring
  · have hDotSub : dot M eta_vec (fun j => psi s_eta_next j - psi s_eta j)
        = dot M eta_vec (psi s_eta_next) - dot M eta_vec (psi s_eta) := by
      unfold dot
      rw [sumN_ext M
        (fun j => eta_vec j * (psi s_eta_next j - psi s_eta j))
        (fun j => eta_vec j * psi s_eta_next j - eta_vec j * psi s_eta j)
        (by intro j hj; ring)]
      exact sumN_minus M (fun j => eta_vec j * psi s_eta_next j)
        (fun j => eta_vec j * psi s_eta j)
    unfold proj_V
    rw [hDotSub]
    ring

end V0229Cert
