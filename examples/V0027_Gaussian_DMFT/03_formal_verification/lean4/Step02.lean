import DMFTFoundations

noncomputable section

namespace V0027Cert

open DMFTFoundations

theorem v0027_step02_dirac_embedding_and_td_decomp
    (N M B : ℕ) (hN : 0 < N) (hM : 0 < M) (hB : 0 < B)
    (eta_w eta_pi gamma sig_pi : ℝ) (hsig_pi : sig_pi ≠ 0)
    (phi : ℕ → Vec) (w w_R : Vec) (s s_next : ℕ)
    (psi_scalar : ℕ → ℝ) (rho Delta R_act fstar : ℕ → ℝ)
    (G : Vec → ℝ → ℝ → ℝ) (w_star : Vec) (thpi_star thmu_star : ℝ)
    (s_idx : ℕ → ℕ) (j : ℕ) :
    (dirac_eval w_star
      (fun w' =>
        dirac_eval thpi_star
          (fun thpi =>
            dirac_eval thmu_star (fun thmu => G w' thpi thmu))) =
      G w_star thpi_star thmu_star) ∧
    (proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
      (Real.sqrt (N : ℝ))⁻¹ *
        (dot N (fun j => w_R j - w j) (phi s) +
          gamma * dot N w (phi s_next))) ∧
    (sumN B
        (fun b =>
          (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
            (fstar b * rho b * Delta b * phi (s_idx b) j)) =
      (eta_w /
          (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) /
          Real.sqrt (B : ℝ)) *
        sumN B
          (fun b => fstar b * rho b * Delta b * phi (s_idx b) j)) ∧
    (sumN B
        (fun b =>
          (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
            (psi_scalar b * force_pi sig_pi (rho b) (Delta b) (R_act b))) =
      (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
        sumN B
          (fun b =>
            psi_scalar b *
              (rho b * Delta b * R_act b / sig_pi ^ 2))) ∧
    (sumN B (fun _ : ℕ => (0 : ℝ)) = 0) := by
  have hdirac :
      dirac_eval w_star
          (fun w' =>
            dirac_eval thpi_star
              (fun thpi =>
                dirac_eval thmu_star (fun thmu => G w' thpi thmu))) =
        G w_star thpi_star thmu_star := by
    calc
      dirac_eval w_star
          (fun w' =>
            dirac_eval thpi_star
              (fun thpi =>
                dirac_eval thmu_star (fun thmu => G w' thpi thmu))) =
          dirac_eval thpi_star
            (fun thpi =>
              dirac_eval thmu_star (fun thmu => G w_star thpi thmu)) := by rfl
      _ = G w_star thpi_star thmu_star := by
        exact eq06_dirac_embedding_elimination thpi_star
          (fun _ : ℝ => thmu_star)
          (fun thpi thmu => G w_star thpi thmu)
  have htd :
      proj_V N phi w_R s + gamma * proj_V N phi w s_next - proj_V N phi w s =
        (Real.sqrt (N : ℝ))⁻¹ *
          (dot N (fun j => w_R j - w j) (phi s) +
            gamma * dot N w (phi s_next)) := by
    exact eq03_v0001_td_residual_decomp N gamma phi w w_R s s_next
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := by exact Nat.cast_nonneg B
  have hsB_sq : Real.sqrt (B : ℝ) ^ 2 = (B : ℝ) :=
    Real.sq_sqrt hB0
  have hdenB : (B : ℝ) * Real.sqrt (N : ℝ) =
      (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt (B : ℝ) := by
    calc
      (B : ℝ) * Real.sqrt (N : ℝ) = (Real.sqrt (B : ℝ) ^ 2) * Real.sqrt (N : ℝ) := by
        exact congrArg (fun x : ℝ => x * Real.sqrt (N : ℝ)) hsB_sq.symm
      _ = (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) * Real.sqrt (B : ℝ) := by
        ring
  have hcw_kw :
      eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) =
        eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) /
          Real.sqrt (B : ℝ) := by
    calc
      eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)) =
          eta_w /
            ((Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) *
              Real.sqrt (B : ℝ)) := by
        rw [hdenB]
      _ = eta_w / (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) /
            Real.sqrt (B : ℝ) := by
        exact (div_div eta_w
          (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ))
          (Real.sqrt (B : ℝ))).symm
  have hw_sum :
      sumN B
          (fun b =>
            (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ))) *
              (fstar b * rho b * Delta b * phi (s_idx b) j)) =
        (eta_w /
            (Real.sqrt (B : ℝ) * Real.sqrt (N : ℝ)) /
            Real.sqrt (B : ℝ)) *
          sumN B
            (fun b => fstar b * rho b * Delta b * phi (s_idx b) j) := by
    rw [sumN_scale_l B (eta_w / ((B : ℝ) * Real.sqrt (N : ℝ)))
      (fun b => fstar b * rho b * Delta b * phi (s_idx b) j)]
    rw [hcw_kw]
  have hpi_sum :
      sumN B
          (fun b =>
            (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
              (psi_scalar b * force_pi sig_pi (rho b) (Delta b) (R_act b))) =
        (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) *
          sumN B
            (fun b =>
              psi_scalar b *
                (rho b * Delta b * R_act b / sig_pi ^ 2)) := by
    rw [sumN_scale_l B (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ)))
      (fun b => psi_scalar b * force_pi sig_pi (rho b) (Delta b) (R_act b))]
    apply congrArg (fun x : ℝ => (eta_pi / ((B : ℝ) * Real.sqrt (M : ℝ))) * x)
    apply sumN_ext
    intro b hb
    unfold force_pi
    rfl
  have hmu_zero : sumN B (fun _ : ℕ => (0 : ℝ)) = 0 := sumN_zero B
  exact ⟨hdirac, htd, hw_sum, hpi_sum, hmu_zero⟩

end V0027Cert
