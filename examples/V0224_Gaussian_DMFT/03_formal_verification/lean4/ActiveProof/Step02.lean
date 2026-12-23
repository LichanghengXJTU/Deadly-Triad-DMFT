import DMFTFoundations

noncomputable section

namespace V0224Cert

open DMFTFoundations

def Step02_c_pi (M B : ℕ) (eta_pi : ℝ) : ℝ :=
  eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))

def Step02_c_eta (M B : ℕ) (eta_f : ℝ) : ℝ :=
  eta_f / ((B : ℝ) * Real.sqrt (M : ℝ))

theorem v0224_step02_dirac_embedding_and_td_decomp
    {Y1 Y2 Y3 : Type*}
    (t1 : Y1) (t2 : Y1 → Y2) (t3 : Y1 → Y2 → Y3)
    (G : Y1 → Y2 → Y3 → ℝ)
    (N M B : ℕ) (P : Param4) (phi psi : ℕ → Vec) (w_R : Vec)
    (s s_next : ℕ) (gamma sig_pi : ℝ)
    (rho Delta R_act : ℝ)
    (rho_b Delta_b R_b : ℕ → ℝ)
    (eta_pi eta_f : ℝ) (k_a k_prime i_prime : ℝ) :
    dirac_eval t1 (fun y1 =>
      dirac_eval (t2 y1) (fun y2 =>
        dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))) =
      G t1 (t2 t1) (t3 t1 (t2 t1)) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w s_next - proj_V N phi P.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - P.p4_w j) (phi s) +
          gamma * dot N P.p4_w (phi s_next))) ∧
    (sumN B (fun b => Step02_c_pi M B eta_pi * force_pi sig_pi (rho_b b) (Delta_b b) (R_b b)) =
      Step02_c_pi M B eta_pi *
        sumN B (fun b => force_pi sig_pi (rho_b b) (Delta_b b) (R_b b))) ∧
    (force_pi sig_pi rho Delta R_act =
      (1 / sig_pi ^ 2) * (rho * Delta * R_act)) ∧
    (Step02_c_eta M B eta_f *
        dot M P.p4_aux (fun j => (i_prime + gamma * rho * k_a - k_prime) * psi s_next j) =
      Step02_c_eta M B eta_f *
          dot M P.p4_aux (fun j => (gamma * rho * k_a) * psi s_next j) +
        Step02_c_eta M B eta_f *
          dot M P.p4_aux (fun j => (i_prime - k_prime) * psi s_next j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 := eq06_dirac_embedding_elimination (Y1 := Y1) (Y2 := Y2)
        t1 t2 (fun y1 y2 => dirac_eval (t3 y1 y2) (fun y3 => G y1 y2 y3))
    have h2 := eq06_dirac_embedding_elimination (Y1 := Y2) (Y2 := Y3)
        (t2 t1) (fun y2 => t3 t1 y2) (fun y2 y3 => G t1 y2 y3)
    exact h1.trans h2
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s s_next
  · exact sumN_scale_l B (Step02_c_pi M B eta_pi)
      (fun b => force_pi sig_pi (rho_b b) (Delta_b b) (R_b b))
  · unfold force_pi
    rw [div_eq_mul_inv]
    ring
  · have hdot :
        dot M P.p4_aux (fun j => (i_prime + gamma * rho * k_a - k_prime) * psi s_next j) =
          dot M P.p4_aux (fun j => (gamma * rho * k_a) * psi s_next j) +
            dot M P.p4_aux (fun j => (i_prime - k_prime) * psi s_next j) := by
      rw [← dot_add_r M P.p4_aux
        (fun j => (gamma * rho * k_a) * psi s_next j)
        (fun j => (i_prime - k_prime) * psi s_next j)]
      unfold dot
      apply sumN_ext M
      intro j hj
      ring
    rw [hdot]
    ring

end V0224Cert
