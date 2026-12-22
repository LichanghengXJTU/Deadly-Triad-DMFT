import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

theorem v0036_ngq_step05_trace_Q_parameters
    (B : ℕ)
    (F rho Delta feta R i_sp f_s f_sp x fw fpi fQ : Vec)
    (sig_pi2 gamma : ℝ) (hsig : sig_pi2 ≠ 0)
    (hfw : ∀ b, fw b = F b * rho b * Delta b)
    (hfpi : ∀ b, fpi b = (((1 / sig_pi2) * feta b) * rho b * Delta b) * R b)
    (hfQ : ∀ b, fQ b = (i_sp b - f_sp b) + gamma * rho b * f_s b) :
    (sumN B (fun b => sumN B (fun c => fw b * fw c * (1 + x b * x c)))
      = (sumN B fw) * (sumN B fw)
        + (sumN B (fun b => fw b * x b)) * (sumN B (fun c => fw c * x c)))
    ∧
    (sumN B (fun b =>
        fQ b ^ 2 + 2 * (fw b * fQ b) + 2 * (fpi b * fQ b)
          + fw b ^ 2 + 2 * (fw b * fpi b) + fpi b ^ 2)
      = sumN B (fun b =>
        ((i_sp b - f_sp b) ^ 2
          + 2 * gamma * rho b * f_s b * (i_sp b - f_sp b)
          + gamma ^ 2 * (rho b) ^ 2 * (f_s b) ^ 2)
        + 2 * (F b * rho b * Delta b * (i_sp b - f_sp b)
               + gamma * F b * (rho b) ^ 2 * Delta b * f_s b)
        + 2 * ((1 / sig_pi2) *
               (feta b * rho b * Delta b * R b * (i_sp b - f_sp b)
                + gamma * feta b * (rho b) ^ 2 * Delta b * R b * f_s b))
        + fw b ^ 2 + 2 * (fw b * fpi b) + fpi b ^ 2)) := by
  constructor
  · have hpair : ∀ u v : Vec,
        sumN B (fun b => sumN B (fun c => u b * v c * (1 + x b * x c)))
          = (sumN B u) * (sumN B v)
            + (sumN B (fun b => u b * x b))
              * (sumN B (fun c => v c * x c)) := by
      intro u v
      have hInner : ∀ b,
          sumN B (fun c => u b * v c * (1 + x b * x c))
            = u b * sumN B v
              + (u b * x b) * sumN B (fun c => v c * x c) := by
        intro b
        calc
          sumN B (fun c => u b * v c * (1 + x b * x c))
              = sumN B (fun c => u b * v c + (u b * x b) * (v c * x c)) := by
                  apply sumN_ext
                  intro c hc
                  ring
          _ = sumN B (fun c => u b * v c)
                + sumN B (fun c => (u b * x b) * (v c * x c)) := by
                  rw [sumN_plus]
          _ = u b * sumN B v
                + (u b * x b) * sumN B (fun c => v c * x c) := by
                  rw [sumN_scale_l, sumN_scale_l]
      calc
        sumN B (fun b => sumN B (fun c => u b * v c * (1 + x b * x c)))
            = sumN B (fun b =>
                u b * sumN B v
                  + (u b * x b) * sumN B (fun c => v c * x c)) := by
                apply sumN_ext
                intro b hb
                exact hInner b
        _ = sumN B (fun b => u b * sumN B v)
              + sumN B (fun b =>
                  (u b * x b) * sumN B (fun c => v c * x c)) := by
                rw [sumN_plus]
        _ = (sumN B u) * (sumN B v)
              + (sumN B (fun b => u b * x b))
                * (sumN B (fun c => v c * x c)) := by
                rw [sumN_scale_r, sumN_scale_r]
    exact hpair fw fw
  · apply sumN_ext
    intro b hb
    rw [hfQ b, hfw b, hfpi b]
    have h38 := eq38_learned_4sector_coupled_second_moment_expansion
      1 1 1 sig_pi2 (F b) (feta b) (rho b) (Delta b) (R b)
      (i_sp b) (f_s b) (f_sp b) gamma hsig
    dsimp only at h38
    simp only [one_mul, one_pow] at h38
    have h1 := h38.1
    have h2 := h38.2.1
    have h3 := h38.2.2
    rw [h1, h2, h3]

end V0036Cert
