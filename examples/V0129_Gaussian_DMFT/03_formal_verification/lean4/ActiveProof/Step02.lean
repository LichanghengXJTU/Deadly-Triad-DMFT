import DMFTFoundations

noncomputable section

namespace V0129Cert

open DMFTFoundations

theorem v0129_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ)
    (gamma sig_pi eta_w eta_pi eta_f : ℝ)
    (P : Param4)
    (w_R : Vec)
    (phi psi : ℕ → Vec)
    (s sp : ℕ)
    (K : ℝ → ℝ → ℝ → ℝ)
    (Delta Ract rho kappa idyn : ℕ → ℝ)
    (state nextState : ℕ → ℕ)
    (j : ℕ)
    (r_nb : ℝ) :
    (dirac_eval
        ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s))
        (fun mpi =>
          dirac_eval
            ((3 : ℝ) / 10 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s))
            (fun mmu =>
              dirac_eval (mmu - mpi) (fun tau => K mpi mmu tau))) =
      K
        ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s))
        ((3 : ℝ) / 10 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s))
        (((3 : ℝ) / 10 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s)) -
          ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s)))) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi P.p4_w sp - proj_V N phi P.p4_w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun k => w_R k - P.p4_w k) (phi s) +
          gamma * dot N P.p4_w (phi sp))) ∧
    (r_nb + gamma * proj_V N phi P.p4_w sp - proj_V N phi P.p4_w s =
      r_nb + gamma * ((Real.sqrt (N : ℝ))⁻¹ * dot N P.p4_w (phi sp)) -
        ((Real.sqrt (N : ℝ))⁻¹ * dot N P.p4_w (phi s))) ∧
    ((((3 : ℝ) / 10 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s)) -
        ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s))) =
      (3 : ℝ) / 10 +
        (Real.sqrt (M : ℝ))⁻¹ *
          dot M (fun k => P.p4_mu k - P.p4_pi k) (psi s)) ∧
    (sumN B
        (fun b =>
          (eta_w * (B : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
            ((1 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (state b))) *
              rho b * Delta b * phi (state b) j)) =
      (eta_w * (B : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹) *
        sumN B
          (fun b =>
            ((1 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (state b))) *
              rho b * Delta b * phi (state b) j))) ∧
    (sumN B
        (fun b =>
          (eta_pi * (B : ℝ)⁻¹ * (Real.sqrt (M : ℝ))⁻¹) *
            (kappa b * force_pi sig_pi (rho b) (Delta b) (Ract b) *
              psi (state b) j)) =
      (eta_pi * (B : ℝ)⁻¹ * (Real.sqrt (M : ℝ))⁻¹) *
        sumN B
          (fun b =>
            kappa b * (rho b * Delta b * Ract b / (sig_pi ^ 2)) *
              psi (state b) j)) ∧
    (sumN B
        (fun b =>
          (eta_f * (B : ℝ)⁻¹ * (Real.sqrt (M : ℝ))⁻¹) *
            ((idyn b -
                (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (nextState b))) +
                gamma * rho b *
                  (1 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (state b)))) *
              psi (nextState b) j)) =
      (eta_f * (B : ℝ)⁻¹ * (Real.sqrt (M : ℝ))⁻¹) *
        sumN B
          (fun b =>
            (idyn b - 1 -
                (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (nextState b)) +
                gamma * rho b +
                gamma * rho b *
                  ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (state b)))) *
              psi (nextState b) j)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq06_dirac_embedding_elimination
        ((Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_pi (psi s))
        (fun _ : ℝ => ((3 : ℝ) / 10 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_mu (psi s)))
        (fun mpi mmu => dirac_eval (mmu - mpi) (fun tau => K mpi mmu tau))]
    rfl
  · exact eq03_v0001_td_residual_decomp N gamma phi P.p4_w w_R s sp
  · unfold proj_V
    ring
  · rw [dot_sub_l M P.p4_mu P.p4_pi (psi s)]
    ring
  · exact sumN_scale_l B
      (eta_w * (B : ℝ)⁻¹ * (Real.sqrt (N : ℝ))⁻¹)
      (fun b =>
        ((1 + (Real.sqrt (M : ℝ))⁻¹ * dot M P.p4_aux (psi (state b))) *
          rho b * Delta b * phi (state b) j))
  · rw [sumN_scale_l]
    apply congrArg (fun t : ℝ => (eta_pi * (B : ℝ)⁻¹ * (Real.sqrt (M : ℝ))⁻¹) * t)
    apply sumN_ext
    intro b hb
    unfold force_pi
    rfl
  · rw [sumN_scale_l]
    apply congrArg (fun t : ℝ => (eta_f * (B : ℝ)⁻¹ * (Real.sqrt (M : ℝ))⁻¹) * t)
    apply sumN_ext
    intro b hb
    ring

end V0129Cert

end
