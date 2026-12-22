import DMFTFoundations

noncomputable section

namespace V0130Cert

open DMFTFoundations

def Step02_Fw (feta rho Delta : ℝ) : ℝ :=
  feta * rho * Delta

def Step02_Feta (indval gamma rho feta fetap : ℝ) : ℝ :=
  indval + gamma * rho * feta - fetap

theorem v0130_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (t1 : ℕ) (t2 t3 : ℕ → ℕ) (G : ℕ → ℕ → ℕ → ℝ)
    (gamma : ℝ) (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (sig_pi rho Delta R_act fstar indval feta fetap : ℝ)
    (etaw etapi etaf : ℝ)
    (u_w u_pi u_mu u_eta : Vec)
    (phi_b psi_b psi'_b : ℕ → Vec) :
    (dirac_eval t1 (fun y1 =>
        dirac_eval (t2 y1) (fun y2 =>
          dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
      = G t1 (t2 t1) (t3 (t2 t1))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s
      = (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next))) ∧
    (force_pi sig_pi rho Delta R_act
      = rho * Delta * R_act * (sig_pi ^ 2)⁻¹) ∧
    (dot M (fun _ => (0 : ℝ)) u_mu = 0) ∧
    (dot N u_w (fun j =>
        (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          sumN B (fun b => Step02_Fw feta rho Delta * phi_b b j))
      = (etaw / ((B : ℝ) * Real.sqrt (N : ℝ))) *
          sumN B (fun b => Step02_Fw feta rho Delta *
            dot N u_w (phi_b b))) ∧
    (dot M u_pi (fun j =>
        (etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          sumN B (fun b =>
            (fstar * force_pi sig_pi rho Delta R_act) * psi_b b j))
      = (etapi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          sumN B (fun b =>
            (fstar * force_pi sig_pi rho Delta R_act) *
              dot M u_pi (psi_b b))) ∧
    (dot M u_eta (fun j =>
        (etaf / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          sumN B (fun b =>
            Step02_Feta indval gamma rho feta fetap * psi'_b b j))
      = (etaf / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          sumN B (fun b =>
            Step02_Feta indval gamma rho feta fetap *
              dot M u_eta (psi'_b b))) ∧
    (dot M u_eta (fun j =>
        sumN B (fun b =>
          (indval + gamma * rho * feta - fetap) * psi'_b b j))
      = dot M u_eta (fun j =>
          sumN B (fun b => indval * psi'_b b j)) +
        dot M u_eta (fun j =>
          sumN B (fun b =>
            (gamma * rho * feta - fetap) * psi'_b b j))) := by
  have hAgg : ∀ (D K : ℕ) (u : Vec) (c : ℝ) (F : ℕ → ℝ) (v : ℕ → Vec),
      dot D u (fun j => c * sumN K (fun b => F b * v b j)) =
        c * sumN K (fun b => F b * dot D u (v b)) := by
    intro D K u c F v
    unfold dot
    calc
      sumN D (fun j => u j * (c * sumN K (fun b => F b * v b j)))
        = sumN D (fun j => c * sumN K (fun b => u j * (F b * v b j))) := by
            apply sumN_ext
            intro j hj
            rw [sumN_scale_l K (u j) (fun b => F b * v b j)]
            ring
      _ = c * sumN D (fun j => sumN K (fun b => u j * (F b * v b j))) := by
            rw [sumN_scale_l D c
              (fun j => sumN K (fun b => u j * (F b * v b j)))]
      _ = c * sumN K (fun b => sumN D (fun j => u j * (F b * v b j))) := by
            rw [sumN_comm D K (fun j b => u j * (F b * v b j))]
      _ = c * sumN K (fun b => F b * sumN D (fun j => u j * v b j)) := by
            apply congrArg (fun z => c * z)
            apply sumN_ext
            intro b hb
            calc
              sumN D (fun j => u j * (F b * v b j))
                = sumN D (fun j => F b * (u j * v b j)) := by
                    apply sumN_ext
                    intro j hj
                    ring
              _ = F b * sumN D (fun j => u j * v b j) := by
                    rw [sumN_scale_l D (F b) (fun j => u j * v b j)]
  have hEtaDecomp :
      dot M u_eta (fun j => sumN B (fun b =>
        (indval + gamma * rho * feta - fetap) * psi'_b b j)) =
        dot M u_eta (fun j => sumN B (fun b => indval * psi'_b b j)) +
        dot M u_eta (fun j => sumN B (fun b =>
          (gamma * rho * feta - fetap) * psi'_b b j)) := by
    have hsum : ∀ j, sumN B (fun b =>
          (indval + gamma * rho * feta - fetap) * psi'_b b j) =
        sumN B (fun b => indval * psi'_b b j) +
        sumN B (fun b => (gamma * rho * feta - fetap) * psi'_b b j) := by
      intro j
      calc
        sumN B (fun b => (indval + gamma * rho * feta - fetap) * psi'_b b j)
          = sumN B (fun b => indval * psi'_b b j +
              (gamma * rho * feta - fetap) * psi'_b b j) := by
                apply sumN_ext
                intro b hb
                ring
        _ = sumN B (fun b => indval * psi'_b b j) +
            sumN B (fun b => (gamma * rho * feta - fetap) * psi'_b b j) := by
                rw [sumN_plus B (fun b => indval * psi'_b b j)
                  (fun b => (gamma * rho * feta - fetap) * psi'_b b j)]
    calc
      dot M u_eta (fun j => sumN B (fun b =>
          (indval + gamma * rho * feta - fetap) * psi'_b b j))
        = dot M u_eta (fun j =>
            sumN B (fun b => indval * psi'_b b j) +
            sumN B (fun b => (gamma * rho * feta - fetap) * psi'_b b j)) := by
              apply congrArg (fun v : Vec => dot M u_eta v)
              funext j
              exact hsum j
      _ = dot M u_eta (fun j => sumN B (fun b => indval * psi'_b b j)) +
          dot M u_eta (fun j => sumN B (fun b =>
            (gamma * rho * feta - fetap) * psi'_b b j)) := by
              exact dot_add_r M u_eta
                (fun j => sumN B (fun b => indval * psi'_b b j))
                (fun j => sumN B (fun b =>
                  (gamma * rho * feta - fetap) * psi'_b b j))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      dirac_eval t1 (fun y1 =>
          dirac_eval (t2 y1) (fun y2 =>
            dirac_eval (t3 y2) (fun y3 => G y1 y2 y3)))
        = dirac_eval (t3 (t2 t1)) (fun y3 => G t1 (t2 t1) y3) := by
            exact eq06_dirac_embedding_elimination t1 t2
              (fun y1 y2 => dirac_eval (t3 y2) (fun y3 => G y1 y2 y3))
      _ = G t1 (t2 t1) (t3 (t2 t1)) := rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  · unfold force_pi
    exact div_eq_mul_inv (rho * Delta * R_act) (sig_pi ^ 2)
  · exact dot_zero_l M u_mu
  · exact hAgg N B u_w (etaw / ((B : ℝ) * Real.sqrt (N : ℝ)))
      (fun _ => Step02_Fw feta rho Delta) phi_b
  · exact hAgg M B u_pi (etapi / ((B : ℝ) * Real.sqrt (M : ℝ)))
      (fun _ => fstar * force_pi sig_pi rho Delta R_act) psi_b
  · exact hAgg M B u_eta (etaf / ((B : ℝ) * Real.sqrt (M : ℝ)))
      (fun _ => Step02_Feta indval gamma rho feta fetap) psi'_b
  · exact hEtaDecomp

end V0130Cert
