import DMFTFoundations

noncomputable section

namespace V0257Cert

open DMFTFoundations

theorem v0257_ngq_step05_trace_Q_parameters
    (B : ℕ) (eta_w eta_pi sig_pi : ℝ)
    (F rho Delta fstar Rk : ℕ → ℝ)
    (hsig : sig_pi ^ 2 ≠ 0) :
    let c : ℕ → ℝ := fun b => (eta_w / (B : ℝ)) * F b * rho b * Delta b
    let a : ℕ → ℝ := fun b =>
      (eta_pi / (B : ℝ)) * fstar b * rho b * Delta b * (Rk b / sig_pi ^ 2)
    (sumN B (fun b => c b ^ 2) =
        (eta_w ^ 2 / (B : ℝ) ^ 2) *
          sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)) ∧
    (sumN B (fun b => a b ^ 2) =
        (eta_pi ^ 2 / (B : ℝ) ^ 2) *
          sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4)) ∧
    (sumN B (fun b => c b * a b) =
        (eta_w * eta_pi / (B : ℝ) ^ 2) *
          sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2)) ∧
    (sumN B (fun b => c b ^ 2 + a b ^ 2 + c b * a b) =
        (eta_w ^ 2 / (B : ℝ) ^ 2) *
            sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) +
          (eta_pi ^ 2 / (B : ℝ) ^ 2) *
            sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4) +
          (eta_w * eta_pi / (B : ℝ) ^ 2) *
            sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2)) := by
  change
    (sumN B (fun b => ((eta_w / (B : ℝ)) * F b * rho b * Delta b) ^ 2) =
        (eta_w ^ 2 / (B : ℝ) ^ 2) *
          sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)) ∧
    (sumN B (fun b => ((eta_pi / (B : ℝ)) * fstar b * rho b * Delta b * (Rk b / sig_pi ^ 2)) ^ 2) =
        (eta_pi ^ 2 / (B : ℝ) ^ 2) *
          sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4)) ∧
    (sumN B (fun b =>
          ((eta_w / (B : ℝ)) * F b * rho b * Delta b) *
            ((eta_pi / (B : ℝ)) * fstar b * rho b * Delta b * (Rk b / sig_pi ^ 2))) =
        (eta_w * eta_pi / (B : ℝ) ^ 2) *
          sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2)) ∧
    (sumN B (fun b =>
          ((eta_w / (B : ℝ)) * F b * rho b * Delta b) ^ 2 +
            ((eta_pi / (B : ℝ)) * fstar b * rho b * Delta b * (Rk b / sig_pi ^ 2)) ^ 2 +
            ((eta_w / (B : ℝ)) * F b * rho b * Delta b) *
              ((eta_pi / (B : ℝ)) * fstar b * rho b * Delta b * (Rk b / sig_pi ^ 2))) =
        (eta_w ^ 2 / (B : ℝ) ^ 2) *
            sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) +
          (eta_pi ^ 2 / (B : ℝ) ^ 2) *
            sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4) +
          (eta_w * eta_pi / (B : ℝ) ^ 2) *
            sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2))
  let c : ℕ → ℝ := fun b => (eta_w / (B : ℝ)) * F b * rho b * Delta b
  let a : ℕ → ℝ := fun b =>
    (eta_pi / (B : ℝ)) * fstar b * rho b * Delta b * (Rk b / sig_pi ^ 2)
  have hsig_ne : sig_pi ≠ 0 := by
    intro h0
    apply hsig
    simpa [h0]
  have hsig4 : sig_pi ^ 4 ≠ 0 := pow_ne_zero 4 hsig_ne
  have hcoef :
      (eta_w / (B : ℝ)) * (eta_pi / (B : ℝ)) =
        eta_w * eta_pi / (B : ℝ) ^ 2 := by
    rw [div_mul_div_comm]
    ring_nf
  have hQww :
      sumN B (fun b => c b ^ 2) =
        (eta_w ^ 2 / (B : ℝ) ^ 2) *
          sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) := by
    calc
      sumN B (fun b => c b ^ 2)
          = sumN B (fun b => (eta_w / (B : ℝ)) ^ 2 *
              ((F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)) := by
            apply sumN_ext
            intro i hi
            change ((eta_w / (B : ℝ)) * F i * rho i * Delta i) ^ 2 =
              (eta_w / (B : ℝ)) ^ 2 * ((F i) ^ 2 * (rho i) ^ 2 * (Delta i) ^ 2)
            ring
      _ = (eta_w / (B : ℝ)) ^ 2 *
            sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) := by
            rw [sumN_scale_l B ((eta_w / (B : ℝ)) ^ 2) (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)]
      _ = (eta_w ^ 2 / (B : ℝ) ^ 2) *
            sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) := by
            rw [div_pow]
  have hQpp :
      sumN B (fun b => a b ^ 2) =
        (eta_pi ^ 2 / (B : ℝ) ^ 2) *
          sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4) := by
    calc
      sumN B (fun b => a b ^ 2)
          = sumN B (fun b => (eta_pi / (B : ℝ)) ^ 2 *
              ((fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4)) := by
            apply sumN_ext
            intro i hi
            change ((eta_pi / (B : ℝ)) * fstar i * rho i * Delta i * (Rk i / sig_pi ^ 2)) ^ 2 =
              (eta_pi / (B : ℝ)) ^ 2 *
                ((fstar i) ^ 2 * (rho i) ^ 2 * (Delta i) ^ 2 * (Rk i) ^ 2 / sig_pi ^ 4)
            field_simp [hsig4]
            ring_nf
      _ = (eta_pi / (B : ℝ)) ^ 2 *
            sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4) := by
            rw [sumN_scale_l B ((eta_pi / (B : ℝ)) ^ 2) (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4)]
      _ = (eta_pi ^ 2 / (B : ℝ) ^ 2) *
            sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4) := by
            rw [div_pow]
  have hQwp :
      sumN B (fun b => c b * a b) =
        (eta_w * eta_pi / (B : ℝ) ^ 2) *
          sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2) := by
    calc
      sumN B (fun b => c b * a b)
          = sumN B (fun b =>
              ((eta_w / (B : ℝ)) * (eta_pi / (B : ℝ))) *
                (F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2)) := by
            apply sumN_ext
            intro i hi
            change ((eta_w / (B : ℝ)) * F i * rho i * Delta i) *
                ((eta_pi / (B : ℝ)) * fstar i * rho i * Delta i * (Rk i / sig_pi ^ 2)) =
              ((eta_w / (B : ℝ)) * (eta_pi / (B : ℝ))) *
                (F i * fstar i * (rho i) ^ 2 * (Delta i) ^ 2 * Rk i / sig_pi ^ 2)
            field_simp [hsig]
            ring_nf
      _ = ((eta_w / (B : ℝ)) * (eta_pi / (B : ℝ))) *
            sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2) := by
            rw [sumN_scale_l B ((eta_w / (B : ℝ)) * (eta_pi / (B : ℝ))) (fun b => F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2)]
      _ = (eta_w * eta_pi / (B : ℝ) ^ 2) *
            sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2) := by
            rw [hcoef]
  have hQcomb :
      sumN B (fun b => c b ^ 2 + a b ^ 2 + c b * a b) =
        (eta_w ^ 2 / (B : ℝ) ^ 2) *
            sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) +
          (eta_pi ^ 2 / (B : ℝ) ^ 2) *
            sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4) +
          (eta_w * eta_pi / (B : ℝ) ^ 2) *
            sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2) := by
    calc
      sumN B (fun b => c b ^ 2 + a b ^ 2 + c b * a b)
          = sumN B (fun b => c b ^ 2 + a b ^ 2) + sumN B (fun b => c b * a b) := by
              rw [sumN_plus B (fun b => c b ^ 2 + a b ^ 2) (fun b => c b * a b)]
      _ = (sumN B (fun b => c b ^ 2) + sumN B (fun b => a b ^ 2)) +
            sumN B (fun b => c b * a b) := by
              rw [sumN_plus B (fun b => c b ^ 2) (fun b => a b ^ 2)]
      _ = (eta_w ^ 2 / (B : ℝ) ^ 2) *
            sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) +
          (eta_pi ^ 2 / (B : ℝ) ^ 2) *
            sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (Rk b) ^ 2 / sig_pi ^ 4) +
          (eta_w * eta_pi / (B : ℝ) ^ 2) *
            sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Delta b) ^ 2 * Rk b / sig_pi ^ 2) := by
              rw [hQww, hQpp, hQwp]
  exact ⟨by simpa [c] using hQww,
    by simpa [a] using hQpp,
    by simpa [c, a] using hQwp,
    by simpa [c, a] using hQcomb⟩

end V0257Cert
