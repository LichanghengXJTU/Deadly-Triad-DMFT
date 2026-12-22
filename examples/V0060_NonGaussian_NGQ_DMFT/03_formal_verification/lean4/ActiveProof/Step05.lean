import DMFTFoundations

noncomputable section

namespace V0060Cert

open DMFTFoundations

theorem v0060_ngq_step05_trace_Q_parameters
    (N B : ℕ) (sig_pi aa bb : ℝ) (hsigpi : sig_pi ≠ 0)
    (F rho Delta R : ℕ → ℝ) :
    (sumN B (fun b => (F b * rho b * Delta b) ^ 2)
      = sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)) ∧
    (sumN B (fun b => (F b * rho b * Delta b) *
        ((F b * rho b * Delta b * R b) / (sig_pi ^ 2)))
      = sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * R b / (sig_pi ^ 2))) ∧
    (sumN B (fun b => ((F b * rho b * Delta b * R b) / (sig_pi ^ 2)) ^ 2)
      = sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (R b) ^ 2 / (sig_pi ^ 4))) ∧
    ((aa ^ 2) * sumN B (fun b => (F b * rho b * Delta b) ^ 2)
      + (2 * aa * bb) * sumN B (fun b => (F b * rho b * Delta b) *
          ((F b * rho b * Delta b * R b) / (sig_pi ^ 2)))
      + (bb ^ 2) * sumN B (fun b => ((F b * rho b * Delta b * R b) / (sig_pi ^ 2)) ^ 2)
     = sumN B (fun b =>
          (aa ^ 2) * ((F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)
          + (2 * aa * bb) * ((F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * R b / (sig_pi ^ 2))
          + (bb ^ 2) * ((F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (R b) ^ 2 / (sig_pi ^ 4)))) := by
  have hsig2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsigpi
  have hsig4 : sig_pi ^ 4 ≠ 0 := pow_ne_zero 4 hsigpi
  have hQww :
      sumN B (fun b => (F b * rho b * Delta b) ^ 2)
        = sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2) := by
    apply sumN_ext
    intro b hb
    ring
  have hQwp :
      sumN B (fun b => (F b * rho b * Delta b) *
          ((F b * rho b * Delta b * R b) / (sig_pi ^ 2)))
        = sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * R b / (sig_pi ^ 2)) := by
    apply sumN_ext
    intro b hb
    field_simp [hsig2]
    ring
  have hQpp :
      sumN B (fun b => ((F b * rho b * Delta b * R b) / (sig_pi ^ 2)) ^ 2)
        = sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (R b) ^ 2 / (sig_pi ^ 4)) := by
    apply sumN_ext
    intro b hb
    field_simp [hsig2, hsig4]
    ring
  have hscale1 :
      aa ^ 2 * sumN B (fun b => F b ^ 2 * rho b ^ 2 * Delta b ^ 2)
        = sumN B (fun b => aa ^ 2 * (F b ^ 2 * rho b ^ 2 * Delta b ^ 2)) := by
    rw [← sumN_scale_l]
  have hscale2 :
      (2 * aa * bb) * sumN B (fun b => F b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b / sig_pi ^ 2)
        = sumN B (fun b => (2 * aa * bb) * (F b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b / sig_pi ^ 2)) := by
    rw [← sumN_scale_l]
  have hscale3 :
      bb ^ 2 * sumN B (fun b => F b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b ^ 2 / sig_pi ^ 4)
        = sumN B (fun b => bb ^ 2 * (F b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b ^ 2 / sig_pi ^ 4)) := by
    rw [← sumN_scale_l]
  have hfinal :
      (aa ^ 2) * sumN B (fun b => (F b * rho b * Delta b) ^ 2)
        + (2 * aa * bb) * sumN B (fun b => (F b * rho b * Delta b) *
            ((F b * rho b * Delta b * R b) / (sig_pi ^ 2)))
        + (bb ^ 2) * sumN B (fun b => ((F b * rho b * Delta b * R b) / (sig_pi ^ 2)) ^ 2)
      = sumN B (fun b =>
          (aa ^ 2) * ((F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)
          + (2 * aa * bb) * ((F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * R b / (sig_pi ^ 2))
          + (bb ^ 2) * ((F b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (R b) ^ 2 / (sig_pi ^ 4))) := by
    rw [hQww, hQwp, hQpp]
    calc
      aa ^ 2 * sumN B (fun b => F b ^ 2 * rho b ^ 2 * Delta b ^ 2)
        + (2 * aa * bb) * sumN B (fun b => F b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b / sig_pi ^ 2)
        + bb ^ 2 * sumN B (fun b => F b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b ^ 2 / sig_pi ^ 4)
      = sumN B (fun b => aa ^ 2 * (F b ^ 2 * rho b ^ 2 * Delta b ^ 2))
        + sumN B (fun b => (2 * aa * bb) * (F b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b / sig_pi ^ 2))
        + sumN B (fun b => bb ^ 2 * (F b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b ^ 2 / sig_pi ^ 4)) := by
          rw [hscale1, hscale2, hscale3]
      _ = sumN B (fun b =>
          aa ^ 2 * (F b ^ 2 * rho b ^ 2 * Delta b ^ 2)
          + (2 * aa * bb) * (F b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b / sig_pi ^ 2)
          + bb ^ 2 * (F b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b ^ 2 / sig_pi ^ 4)) := by
          rw [← sumN_plus, ← sumN_plus]
  exact ⟨hQww, hQwp, hQpp, hfinal⟩

end V0060Cert
