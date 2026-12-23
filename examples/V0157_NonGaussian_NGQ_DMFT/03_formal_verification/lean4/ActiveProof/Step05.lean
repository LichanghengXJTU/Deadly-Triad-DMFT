import DMFTFoundations

noncomputable section

namespace V0157Cert

open DMFTFoundations

theorem v0157_ngq_step05_trace_Q_parameters
    (B : ℕ) (hB : 0 < B)
    (kc ka rho delta Ract : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ)
    (sig_pi2 : ℝ) (hsig : sig_pi2 ≠ 0) :
    let A : ℕ → ℝ := fun b => rho b * delta b
    let C : ℕ → ℝ := fun b => rho b * delta b * Ract b / sig_pi2
    let cw : Vec := fun b => kc b * A b
    let cp : Vec := fun b => ka b * C b
    let winv : ℝ := 1 / ((B : ℝ) ^ 2)
    (winv * blin B B K cw cw =
      winv * blin B B (fun b c => K b c * A b * A c) kc kc)
    ∧
    (winv * blin B B K cp cp =
      winv * blin B B (fun b c => K b c * C b * C c) ka ka)
    ∧
    (winv * blin B B K cw cp =
      winv * blin B B (fun b c => K b c * A b * C c) kc ka) := by
  dsimp only
  constructor
  · have h1 :
        blin B B K
            (fun b => kc b * (rho b * delta b))
            (fun b => kc b * (rho b * delta b)) =
        blin B B
            (fun b c => K b c * (rho b * delta b) * (rho c * delta c))
            kc kc := by
      unfold blin
      apply sumN_ext B
      intro i hi
      apply sumN_ext B
      intro j hj
      ring
    exact congrArg (fun t : ℝ => (1 / ((B : ℝ) ^ 2)) * t) h1
  · constructor
    · have h2 :
          blin B B K
              (fun b => ka b * ((rho b * delta b * Ract b) / sig_pi2))
              (fun b => ka b * ((rho b * delta b * Ract b) / sig_pi2)) =
          blin B B
              (fun b c => K b c *
                ((rho b * delta b * Ract b) / sig_pi2) *
                ((rho c * delta c * Ract c) / sig_pi2))
              ka ka := by
        unfold blin
        apply sumN_ext B
        intro i hi
        apply sumN_ext B
        intro j hj
        ring
      exact congrArg (fun t : ℝ => (1 / ((B : ℝ) ^ 2)) * t) h2
    · have h3 :
          blin B B K
              (fun b => kc b * (rho b * delta b))
              (fun b => ka b * ((rho b * delta b * Ract b) / sig_pi2)) =
          blin B B
              (fun b c => K b c * (rho b * delta b) *
                ((rho c * delta c * Ract c) / sig_pi2))
              kc ka := by
        unfold blin
        apply sumN_ext B
        intro i hi
        apply sumN_ext B
        intro j hj
        ring
      exact congrArg (fun t : ℝ => (1 / ((B : ℝ) ^ 2)) * t) h3

end V0157Cert
