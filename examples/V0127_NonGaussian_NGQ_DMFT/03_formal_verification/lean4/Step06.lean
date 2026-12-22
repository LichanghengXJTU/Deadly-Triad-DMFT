import DMFTFoundations

noncomputable section

namespace V0127Cert

open DMFTFoundations

private def step06_H (B : ℕ) (x : Vec) : ℝ :=
  (1 / (B : ℝ)) * sumN B x

private def step06_C (B : ℕ) (x : Vec) : ℝ :=
  (B : ℝ) * step06_H B x - sumN B x

private def step06_pair (B : ℕ) (xw xpi xmu xeta : Vec) : ℝ :=
  sumN B (fun b =>
    xw b * xpi b + xw b * xmu b + xw b * xeta b +
    xpi b * xmu b + xpi b * xeta b + xmu b * xeta b)

private def step06_AC (B : ℕ) (xw xpi xmu xeta : Vec)
    (Lw Lpi Lmu Leta : ℝ) : ℝ :=
  ((B : ℝ) / 2) * ((step06_H B xw) ^ 2 + (step06_H B xpi) ^ 2 +
    (step06_H B xmu) ^ 2 + (step06_H B xeta) ^ 2) +
  (Lw * step06_C B xw + Lpi * step06_C B xpi +
    Lmu * step06_C B xmu + Leta * step06_C B xeta)

private def step06_traj (B : ℕ) (xw xpi xmu xeta : Vec) : ℝ :=
  sumN B (fun b =>
    (1 / 2) * ((xw b - step06_H B xw) ^ 2 +
      (xpi b - step06_H B xpi) ^ 2 +
      (xmu b - step06_H B xmu) ^ 2 +
      (xeta b - step06_H B xeta) ^ 2))

private def step06_GA (B : ℕ) (xw xpi xmu xeta : Vec) : ℝ :=
  sumN B (fun b =>
    (1 / 2) * (xw b + xpi b + xmu b + xeta b) ^ 2)

private theorem step06_sumN_const (n : ℕ) (c : ℝ) :
    sumN n (fun _ => c) = (n : ℝ) * c := by
  induction n with
  | zero =>
      simp [sumN]
  | succ n ih =>
      calc
        sumN (n + 1) (fun _ => c) = sumN n (fun _ => c) + c := by
          simp [sumN, Finset.sum_range_succ]
        _ = (n : ℝ) * c + c := by rw [ih]
        _ = ((n + 1 : ℕ) : ℝ) * c := by
          rw [Nat.cast_succ]
          ring

private theorem step06_sumN_four (n : ℕ) (f1 f2 f3 f4 : ℕ → ℝ) :
    sumN n (fun i => f1 i + f2 i + f3 i + f4 i) =
      sumN n f1 + sumN n f2 + sumN n f3 + sumN n f4 := by
  calc
    sumN n (fun i => f1 i + f2 i + f3 i + f4 i)
        = sumN n (fun i => (f1 i + f2 i + f3 i) + f4 i) := rfl
    _ = sumN n (fun i => f1 i + f2 i + f3 i) + sumN n f4 := by
        rw [sumN_plus]
    _ = (sumN n (fun i => f1 i + f2 i) + sumN n f3) + sumN n f4 := by
        rw [sumN_plus]
    _ = ((sumN n f1 + sumN n f2) + sumN n f3) + sumN n f4 := by
        rw [sumN_plus]

private theorem step06_C_eq_zero (B : ℕ) (hB : 0 < B) (x : Vec) :
    step06_C B x = 0 := by
  have hBne : (B : ℝ) ≠ 0 := by
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    exact ne_of_gt hBpos
  unfold step06_C step06_H
  field_simp [hBne]

private theorem step06_sum_shift_sq (B : ℕ) (hB : 0 < B) (x : Vec) :
    sumN B (fun b => (x b - step06_H B x) ^ 2) =
      sumN B (fun b => (x b) ^ 2) - (B : ℝ) * (step06_H B x) ^ 2 := by
  let H := step06_H B x
  have hBne : (B : ℝ) ≠ 0 := by
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    exact ne_of_gt hBpos
  have hBH : (B : ℝ) * H = sumN B x := by
    dsimp [H, step06_H]
    field_simp [hBne]
  calc
    sumN B (fun b => (x b - H) ^ 2)
        = sumN B (fun b => (x b) ^ 2 - (2 * H) * x b + H ^ 2) := by
          apply sumN_ext
          intro b hb
          ring
    _ = sumN B (fun b => ((x b) ^ 2 - (2 * H) * x b) + H ^ 2) := rfl
    _ = sumN B (fun b => (x b) ^ 2 - (2 * H) * x b) +
          sumN B (fun _ => H ^ 2) := by
          rw [sumN_plus]
    _ = (sumN B (fun b => (x b) ^ 2) -
          sumN B (fun b => (2 * H) * x b)) +
          sumN B (fun _ => H ^ 2) := by
          rw [sumN_minus]
    _ = (sumN B (fun b => (x b) ^ 2) - (2 * H) * sumN B x) +
          (B : ℝ) * H ^ 2 := by
          rw [sumN_scale_l, step06_sumN_const]
    _ = (sumN B (fun b => (x b) ^ 2) - (2 * H) * ((B : ℝ) * H)) +
          (B : ℝ) * H ^ 2 := by
          rw [← hBH]
    _ = sumN B (fun b => (x b) ^ 2) - (B : ℝ) * H ^ 2 := by
          ring

theorem v0127_ngq_step06_weighted_macro_split
    (N M B : ℕ) (hB : 0 < B) (X : Param4)
    (Lw Lpi Lmu Leta : ℝ) :
    step06_pair B X.p4_w X.p4_pi X.p4_mu X.p4_aux
      + step06_AC B X.p4_w X.p4_pi X.p4_mu X.p4_aux Lw Lpi Lmu Leta
      + step06_traj B X.p4_w X.p4_pi X.p4_mu X.p4_aux
    = step06_GA B X.p4_w X.p4_pi X.p4_mu X.p4_aux := by
  let Zmat : Mat := fun _ _ => (0 : ℝ)
  let KB0 : KernelBlocks := ⟨Zmat, Zmat, Zmat, Zmat, Zmat, Zmat⟩
  let X3 : Param3 := ⟨X.p4_w, X.p4_pi, X.p4_mu⟩
  let Xhat3 : Param3 := X3
  let OP0 : CollectiveOP :=
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let L0 : ConjugateOP :=
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  have _h12 := eq12_macro_action_three_part_split
    N M B KB0 (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ)
    (fun _ : ℕ => (0 : ℝ)) X3 Xhat3
    (fun _ : ℕ => (0 : ℝ)) (fun _ : ℕ => (0 : ℝ))
    (fun _ : ℕ => (0 : ℝ)) (fun _ : ℕ => (0 : ℝ)) (fun _ : ℕ => (0 : ℝ))
    OP0 L0 hB
  let xw := X.p4_w
  let xpi := X.p4_pi
  let xmu := X.p4_mu
  let xeta := X.p4_aux
  let Hw := step06_H B xw
  let Hpi := step06_H B xpi
  let Hmu := step06_H B xmu
  let Heta := step06_H B xeta
  have hCw : step06_C B xw = 0 := step06_C_eq_zero B hB xw
  have hCpi : step06_C B xpi = 0 := step06_C_eq_zero B hB xpi
  have hCmu : step06_C B xmu = 0 := step06_C_eq_zero B hB xmu
  have hCeta : step06_C B xeta = 0 := step06_C_eq_zero B hB xeta
  have hAC :
      step06_AC B xw xpi xmu xeta Lw Lpi Lmu Leta =
        ((B : ℝ) / 2) * (Hw ^ 2 + Hpi ^ 2 + Hmu ^ 2 + Heta ^ 2) := by
    dsimp [step06_AC, Hw, Hpi, Hmu, Heta]
    rw [hCw, hCpi, hCmu, hCeta]
    ring
  have hTraj :
      step06_traj B xw xpi xmu xeta =
        (1 / 2) * ((sumN B (fun b => (xw b) ^ 2) +
          sumN B (fun b => (xpi b) ^ 2) +
          sumN B (fun b => (xmu b) ^ 2) +
          sumN B (fun b => (xeta b) ^ 2)) -
          (B : ℝ) * (Hw ^ 2 + Hpi ^ 2 + Hmu ^ 2 + Heta ^ 2)) := by
    dsimp [step06_traj, Hw, Hpi, Hmu, Heta]
    have hInner :
        sumN B (fun b =>
          (xw b - step06_H B xw) ^ 2 +
          (xpi b - step06_H B xpi) ^ 2 +
          (xmu b - step06_H B xmu) ^ 2 +
          (xeta b - step06_H B xeta) ^ 2) =
        (sumN B (fun b => (xw b) ^ 2) +
          sumN B (fun b => (xpi b) ^ 2) +
          sumN B (fun b => (xmu b) ^ 2) +
          sumN B (fun b => (xeta b) ^ 2)) -
        (B : ℝ) * ((step06_H B xw) ^ 2 + (step06_H B xpi) ^ 2 +
          (step06_H B xmu) ^ 2 + (step06_H B xeta) ^ 2) := by
      rw [step06_sumN_four]
      rw [step06_sum_shift_sq B hB xw, step06_sum_shift_sq B hB xpi,
        step06_sum_shift_sq B hB xmu, step06_sum_shift_sq B hB xeta]
      ring
    calc
      sumN B (fun b =>
        (1 / 2) * ((xw b - step06_H B xw) ^ 2 +
          (xpi b - step06_H B xpi) ^ 2 +
          (xmu b - step06_H B xmu) ^ 2 +
          (xeta b - step06_H B xeta) ^ 2)) =
        (1 / 2) * sumN B (fun b =>
          (xw b - step06_H B xw) ^ 2 +
          (xpi b - step06_H B xpi) ^ 2 +
          (xmu b - step06_H B xmu) ^ 2 +
          (xeta b - step06_H B xeta) ^ 2) := by
        rw [sumN_scale_l]
      _ = (1 / 2) * ((sumN B (fun b => (xw b) ^ 2) +
          sumN B (fun b => (xpi b) ^ 2) +
          sumN B (fun b => (xmu b) ^ 2) +
          sumN B (fun b => (xeta b) ^ 2)) -
          (B : ℝ) * ((step06_H B xw) ^ 2 + (step06_H B xpi) ^ 2 +
            (step06_H B xmu) ^ 2 + (step06_H B xeta) ^ 2)) := by
        rw [hInner]
  have hHalfQ :
      (1 / 2) * (sumN B (fun b => (xw b) ^ 2) +
        sumN B (fun b => (xpi b) ^ 2) +
        sumN B (fun b => (xmu b) ^ 2) +
        sumN B (fun b => (xeta b) ^ 2)) =
      sumN B (fun b =>
        (1 / 2) * ((xw b) ^ 2 + (xpi b) ^ 2 + (xmu b) ^ 2 + (xeta b) ^ 2)) := by
    rw [← step06_sumN_four B (fun b => (xw b) ^ 2)
      (fun b => (xpi b) ^ 2) (fun b => (xmu b) ^ 2)
      (fun b => (xeta b) ^ 2)]
    rw [← sumN_scale_l]
  have hCancel :
      step06_AC B xw xpi xmu xeta Lw Lpi Lmu Leta +
        step06_traj B xw xpi xmu xeta =
      (1 / 2) * (sumN B (fun b => (xw b) ^ 2) +
        sumN B (fun b => (xpi b) ^ 2) +
        sumN B (fun b => (xmu b) ^ 2) +
        sumN B (fun b => (xeta b) ^ 2)) := by
    rw [hAC, hTraj]
    ring
  change
    step06_pair B xw xpi xmu xeta +
      step06_AC B xw xpi xmu xeta Lw Lpi Lmu Leta +
      step06_traj B xw xpi xmu xeta =
    step06_GA B xw xpi xmu xeta
  calc
    step06_pair B xw xpi xmu xeta +
        step06_AC B xw xpi xmu xeta Lw Lpi Lmu Leta +
        step06_traj B xw xpi xmu xeta
      = step06_pair B xw xpi xmu xeta +
          (step06_AC B xw xpi xmu xeta Lw Lpi Lmu Leta +
            step06_traj B xw xpi xmu xeta) := by
        rw [add_assoc]
    _ = step06_pair B xw xpi xmu xeta +
          ((1 / 2) * (sumN B (fun b => (xw b) ^ 2) +
            sumN B (fun b => (xpi b) ^ 2) +
            sumN B (fun b => (xmu b) ^ 2) +
            sumN B (fun b => (xeta b) ^ 2))) := by
        rw [hCancel]
    _ = step06_pair B xw xpi xmu xeta +
          sumN B (fun b =>
            (1 / 2) * ((xw b) ^ 2 + (xpi b) ^ 2 +
              (xmu b) ^ 2 + (xeta b) ^ 2)) := by
        rw [hHalfQ]
    _ = sumN B (fun b =>
          (xw b * xpi b + xw b * xmu b + xw b * xeta b +
            xpi b * xmu b + xpi b * xeta b + xmu b * xeta b) +
          (1 / 2) * ((xw b) ^ 2 + (xpi b) ^ 2 +
            (xmu b) ^ 2 + (xeta b) ^ 2)) := by
        dsimp [step06_pair]
        rw [← sumN_plus]
    _ = step06_GA B xw xpi xmu xeta := by
        dsimp [step06_GA]
        apply sumN_ext
        intro b hb
        ring

end V0127Cert

end
