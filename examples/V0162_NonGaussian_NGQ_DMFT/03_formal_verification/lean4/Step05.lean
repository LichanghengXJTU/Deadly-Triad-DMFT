import DMFTFoundations

noncomputable section

namespace V0162Cert

open DMFTFoundations

def Step05_norm (B : ℕ) : ℝ := (1 : ℝ) / ((B : ℝ) ^ 2)

def Step05_Qww (B : ℕ) (Kdiag : ℕ → ℝ) (kc : Vec) : ℝ :=
  Step05_norm B * sumN B (fun b => Kdiag b * kc b * kc b)

def Step05_Qwpi (B : ℕ) (Kdiag : ℕ → ℝ) (kc ka : Vec) : ℝ :=
  Step05_norm B * sumN B (fun b => Kdiag b * kc b * ka b)

def Step05_Qpipi (B : ℕ) (Kdiag : ℕ → ℝ) (ka : Vec) : ℝ :=
  Step05_norm B * sumN B (fun b => Kdiag b * ka b * ka b)

def Step05_Qtot (B : ℕ) (Kdiag : ℕ → ℝ) (kc ka : Vec) : ℝ :=
  Step05_Qww B Kdiag kc + 2 * Step05_Qwpi B Kdiag kc ka + Step05_Qpipi B Kdiag ka

def Step05_Qsquare (B : ℕ) (Kdiag : ℕ → ℝ) (kc ka : Vec) : ℝ :=
  Step05_norm B * sumN B (fun b => Kdiag b * (kc b + ka b) * (kc b + ka b))

theorem v0162_ngq_step05_trace_Q_parameters
    (B : ℕ) (Kdiag : ℕ → ℝ) (kc ka : Vec) :
    Step05_Qtot B Kdiag kc ka = Step05_Qsquare B Kdiag kc ka := by
  let A : ℕ → ℝ := fun b => Kdiag b * kc b * kc b
  let C : ℕ → ℝ := fun b => Kdiag b * kc b * ka b
  let D : ℕ → ℝ := fun b => Kdiag b * ka b * ka b
  let S : ℕ → ℝ := fun b => Kdiag b * (kc b + ka b) * (kc b + ka b)
  have hSreplace :
      sumN B S = sumN B (fun b => A b + 2 * C b + D b) := by
    apply sumN_ext
    intro b hb
    dsimp only [S, A, C, D]
    ring
  have h1 :
      sumN B (fun b => A b + 2 * C b + D b)
        = sumN B (fun b => A b + 2 * C b) + sumN B D := by
    exact sumN_plus B (fun b => A b + 2 * C b) D
  have h2 :
      sumN B (fun b => A b + 2 * C b)
        = sumN B A + sumN B (fun b => 2 * C b) := by
    exact sumN_plus B A (fun b => 2 * C b)
  have h3 :
      sumN B (fun b => 2 * C b) = 2 * sumN B C := by
    exact sumN_scale_l B 2 C
  have hS :
      sumN B S = sumN B A + 2 * sumN B C + sumN B D := by
    calc
      sumN B S = sumN B (fun b => A b + 2 * C b + D b) := hSreplace
      _ = sumN B (fun b => A b + 2 * C b) + sumN B D := h1
      _ = (sumN B A + sumN B (fun b => 2 * C b)) + sumN B D := by rw [h2]
      _ = (sumN B A + 2 * sumN B C) + sumN B D := by rw [h3]
  have hTot :
      Step05_Qtot B Kdiag kc ka =
        Step05_norm B * (sumN B A + 2 * sumN B C + sumN B D) := by
    unfold Step05_Qtot Step05_Qww Step05_Qwpi Step05_Qpipi
    dsimp only [A, C, D]
    ring
  have hSquare : Step05_Qsquare B Kdiag kc ka = Step05_norm B * sumN B S := by
    rfl
  calc
    Step05_Qtot B Kdiag kc ka
        = Step05_norm B * (sumN B A + 2 * sumN B C + sumN B D) := hTot
    _ = Step05_norm B * sumN B S := by
          exact congrArg (fun x : ℝ => Step05_norm B * x) hS.symm
    _ = Step05_Qsquare B Kdiag kc ka := hSquare.symm

end V0162Cert
