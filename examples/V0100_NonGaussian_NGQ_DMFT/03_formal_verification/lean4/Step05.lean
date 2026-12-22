import DMFTFoundations

noncomputable section

namespace V0100Cert

open DMFTFoundations

def Step05_Qww (B : ℕ) (K : Mat) (u : Vec) : ℝ :=
  blin B B K u u

def Step05_Qpipi (B : ℕ) (K : Mat) (u : Vec) : ℝ :=
  blin B B K u u

def Step05_Qwpi (B : ℕ) (K : Mat) (u v : Vec) : ℝ :=
  blin B B K u v

theorem v0100_ngq_step05_trace_Q_parameters
    (B : ℕ) (K : Mat) (kc ka : Vec)
    (hK : ∀ i j, i < B → j < B → K i j = K j i) :
    Step05_Qww B K (fun b => kc b + ka b) =
      Step05_Qww B K kc + Step05_Qpipi B K ka +
        2 * Step05_Qwpi B K kc ka := by
  unfold Step05_Qww Step05_Qpipi Step05_Qwpi blin
  have hsum4 : ∀ (f1 f2 f3 f4 : ℕ → ℝ),
      sumN B (fun i => f1 i + f2 i + f3 i + f4 i) =
        sumN B f1 + sumN B f2 + sumN B f3 + sumN B f4 := by
    intro f1 f2 f3 f4
    rw [sumN_plus, sumN_plus, sumN_plus]
  have hinner : ∀ b : ℕ,
      sumN B (fun c => (kc b + ka b) * K b c * (kc c + ka c)) =
        sumN B (fun c => kc b * K b c * kc c) +
        sumN B (fun c => kc b * K b c * ka c) +
        sumN B (fun c => ka b * K b c * kc c) +
        sumN B (fun c => ka b * K b c * ka c) := by
    intro b
    let f1 : ℕ → ℝ := fun c => kc b * K b c * kc c
    let f2 : ℕ → ℝ := fun c => kc b * K b c * ka c
    let f3 : ℕ → ℝ := fun c => ka b * K b c * kc c
    let f4 : ℕ → ℝ := fun c => ka b * K b c * ka c
    have hcalc :
        sumN B (fun c => (kc b + ka b) * K b c * (kc c + ka c)) =
          sumN B f1 + sumN B f2 + sumN B f3 + sumN B f4 := by
      calc
        sumN B (fun c => (kc b + ka b) * K b c * (kc c + ka c))
            = sumN B (fun c => f1 c + f2 c + f3 c + f4 c) := by
          apply sumN_ext
          intro c hc
          dsimp [f1, f2, f3, f4]
          ring
        _ = sumN B f1 + sumN B f2 + sumN B f3 + sumN B f4 := hsum4 f1 f2 f3 f4
    simpa [f1, f2, f3, f4] using hcalc
  have hcross :
      sumN B (fun b => sumN B (fun c => ka b * K b c * kc c)) =
        sumN B (fun b => sumN B (fun c => kc b * K b c * ka c)) := by
    rw [sumN_comm B B (fun i j => ka i * K i j * kc j)]
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    rw [hK c b hc hb]
    ring
  have houter :
      sumN B (fun b => sumN B (fun c => (kc b + ka b) * K b c * (kc c + ka c))) =
        sumN B (fun b => sumN B (fun c => kc b * K b c * kc c)) +
        sumN B (fun b => sumN B (fun c => kc b * K b c * ka c)) +
        sumN B (fun b => sumN B (fun c => ka b * K b c * kc c)) +
        sumN B (fun b => sumN B (fun c => ka b * K b c * ka c)) := by
    calc
      sumN B (fun b => sumN B (fun c => (kc b + ka b) * K b c * (kc c + ka c)))
          = sumN B (fun b =>
              sumN B (fun c => kc b * K b c * kc c) +
              sumN B (fun c => kc b * K b c * ka c) +
              sumN B (fun c => ka b * K b c * kc c) +
              sumN B (fun c => ka b * K b c * ka c)) := by
        apply sumN_ext
        intro b hb
        exact hinner b
      _ = sumN B (fun b => sumN B (fun c => kc b * K b c * kc c)) +
          sumN B (fun b => sumN B (fun c => kc b * K b c * ka c)) +
          sumN B (fun b => sumN B (fun c => ka b * K b c * kc c)) +
          sumN B (fun b => sumN B (fun c => ka b * K b c * ka c)) := by
        exact hsum4
          (fun b => sumN B (fun c => kc b * K b c * kc c))
          (fun b => sumN B (fun c => kc b * K b c * ka c))
          (fun b => sumN B (fun c => ka b * K b c * kc c))
          (fun b => sumN B (fun c => ka b * K b c * ka c))
  rw [houter, hcross]
  ring

end V0100Cert
