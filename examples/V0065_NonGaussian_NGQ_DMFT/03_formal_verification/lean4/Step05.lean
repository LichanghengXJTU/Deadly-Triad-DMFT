import DMFTFoundations

noncomputable section

namespace V0065Cert

open DMFTFoundations

def Step05_Fw (f_eta rho Delta : ℕ → ℝ) : ℕ → ℝ :=
  fun b => f_eta b * rho b * Delta b

def Step05_Fpi (F rho Delta R : ℕ → ℝ) (sig_pi2 : ℝ) : ℕ → ℝ :=
  fun b => F b * rho b * Delta b * R b / sig_pi2

def Step05_H (i_next f_next rho f_eta : ℕ → ℝ) (gamma : ℝ) : ℕ → ℝ :=
  fun b => i_next b + gamma * rho b * f_eta b - f_next b

theorem v0065_ngq_step05_trace_Q_parameters
    (B : ℕ) (gamma sig_pi2 : ℝ)
    (kc ka : ℕ → ℝ)
    (f_eta rho Delta F R i_next f_next : ℕ → ℝ)
    (hsp2 : sig_pi2 ≠ 0)
    (hkc : ∀ b, b < B → kc b = f_eta b * rho b * Delta b)
    (hka : ∀ b, b < B → ka b = F b * rho b * Delta b * R b / sig_pi2) :
    (1 / (B : ℝ)) * sumN B
        (fun b => Step05_Fw f_eta rho Delta b * Step05_Fw f_eta rho Delta b) =
      (1 / (B : ℝ)) * sumN B (fun b => kc b * kc b) ∧
    (1 / (B : ℝ)) * sumN B
        (fun b => Step05_Fw f_eta rho Delta b *
          Step05_Fpi F rho Delta R sig_pi2 b) =
      (1 / (B : ℝ)) * sumN B (fun b => kc b * ka b) ∧
    (1 / (B : ℝ)) * sumN B
        (fun b => Step05_Fpi F rho Delta R sig_pi2 b *
          Step05_Fpi F rho Delta R sig_pi2 b) =
      (1 / (B : ℝ)) * sumN B (fun b => ka b * ka b) ∧
    (1 / (B : ℝ)) * sumN B
        (fun b => (Step05_H i_next f_next rho f_eta gamma b) ^ 2) =
      (1 / (B : ℝ)) * sumN B
        (fun b => (i_next b - f_next b) ^ 2
          + 2 * gamma * rho b * f_eta b * (i_next b - f_next b)
          + gamma ^ 2 * (rho b) ^ 2 * (f_eta b) ^ 2) := by
  have hFw : ∀ b, b < B → Step05_Fw f_eta rho Delta b = kc b := by
    intro b hb
    unfold Step05_Fw
    exact (hkc b hb).symm
  have hFpi : ∀ b, b < B →
      Step05_Fpi F rho Delta R sig_pi2 b = ka b := by
    intro b hb
    unfold Step05_Fpi
    exact (hka b hb).symm
  have hSww :
      sumN B (fun b => Step05_Fw f_eta rho Delta b *
        Step05_Fw f_eta rho Delta b) =
      sumN B (fun b => kc b * kc b) := by
    apply sumN_ext
    intro b hb
    simpa [hFw b hb]
  have hSwpi :
      sumN B (fun b => Step05_Fw f_eta rho Delta b *
        Step05_Fpi F rho Delta R sig_pi2 b) =
      sumN B (fun b => kc b * ka b) := by
    apply sumN_ext
    intro b hb
    simpa [hFw b hb, hFpi b hb]
  have hSpipi :
      sumN B (fun b => Step05_Fpi F rho Delta R sig_pi2 b *
        Step05_Fpi F rho Delta R sig_pi2 b) =
      sumN B (fun b => ka b * ka b) := by
    apply sumN_ext
    intro b hb
    simpa [hFpi b hb]
  have hExpPoint : ∀ b, b < B →
      (Step05_H i_next f_next rho f_eta gamma b) ^ 2 =
        (i_next b - f_next b) ^ 2
        + 2 * gamma * rho b * f_eta b * (i_next b - f_next b)
        + gamma ^ 2 * (rho b) ^ 2 * (f_eta b) ^ 2 := by
    intro b _hb
    have h38 := eq38_learned_4sector_coupled_second_moment_expansion
      0 0 1 sig_pi2 1 1 (rho b) (Delta b) (R b)
      (i_next b) (f_eta b) (f_next b) gamma hsp2
    dsimp only at h38
    rcases h38 with ⟨h38sq, _⟩
    have h1 : ((i_next b - f_next b) + gamma * rho b * f_eta b) ^ 2 =
        (i_next b - f_next b) ^ 2
        + 2 * gamma * rho b * f_eta b * (i_next b - f_next b)
        + gamma ^ 2 * (rho b) ^ 2 * (f_eta b) ^ 2 := by
      simpa using h38sq
    have hH : Step05_H i_next f_next rho f_eta gamma b =
        (i_next b - f_next b) + gamma * rho b * f_eta b := by
      unfold Step05_H
      ring
    rw [hH]
    exact h1
  have hSeta :
      sumN B
        (fun b => (Step05_H i_next f_next rho f_eta gamma b) ^ 2) =
      sumN B
        (fun b => (i_next b - f_next b) ^ 2
          + 2 * gamma * rho b * f_eta b * (i_next b - f_next b)
          + gamma ^ 2 * (rho b) ^ 2 * (f_eta b) ^ 2) := by
    apply sumN_ext
    intro b hb
    exact hExpPoint b hb
  exact ⟨congrArg (fun t : ℝ => (1 / (B : ℝ)) * t) hSww,
    congrArg (fun t : ℝ => (1 / (B : ℝ)) * t) hSwpi,
    congrArg (fun t : ℝ => (1 / (B : ℝ)) * t) hSpipi,
    congrArg (fun t : ℝ => (1 / (B : ℝ)) * t) hSeta⟩

end V0065Cert

end
