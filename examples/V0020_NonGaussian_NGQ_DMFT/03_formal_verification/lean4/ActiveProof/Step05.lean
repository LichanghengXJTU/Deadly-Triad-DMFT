import DMFTFoundations

noncomputable section

namespace V0020Cert

open DMFTFoundations

def Step05_Qww (B : ℕ) (kc H : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => (kc b * H b) ^ 2)

def Step05_Qww_unit (B : ℕ) (H : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => (H b) ^ 2)

def Step05_Qwp (B : ℕ) (kc ka H U : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => (kc b * H b) * (ka b * U b))

def Step05_Qwp_trace (B : ℕ) (ka H U : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => (ka b * H b) * U b)

def Step05_Qpp_raw (B : ℕ) (ka U : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => (ka b * U b) ^ 2)

def Step05_Qpp (B : ℕ) (ka U : ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => (ka b) ^ 2 * (U b) ^ 2)

def Step05_z (kc ka H U : ℕ → ℝ) (b i : ℕ) : ℝ :=
  match i with
  | 0 => kc b * H b
  | 1 => ka b * U b
  | _ => 0

def Step05_Qmat (B : ℕ) (kc ka H U : ℕ → ℝ) : Mat :=
  fun i j =>
    (1 / (B : ℝ)) *
      sumN B (fun b => Step05_z kc ka H U b i * Step05_z kc ka H U b j)

theorem v0020_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka H U : ℕ → ℝ)
    (hkc : ∀ b, b < B → kc b = 1) :
    (Step05_Qww B kc H = Step05_Qww_unit B H) ∧
    (Step05_Qwp B kc ka H U = Step05_Qwp_trace B ka H U) ∧
    (Step05_Qpp_raw B ka U = Step05_Qpp B ka U) ∧
    (Step05_Qmat B kc ka H U 0 0 = Step05_Qww_unit B H) ∧
    (Step05_Qmat B kc ka H U 0 1 = Step05_Qwp_trace B ka H U) ∧
    (Step05_Qmat B kc ka H U 1 1 = Step05_Qpp B ka U) := by
  have hww_sum :
      sumN B (fun b => (kc b * H b) ^ 2) =
      sumN B (fun b => (H b) ^ 2) := by
    apply sumN_ext
    intro b hb
    rw [hkc b hb]
    ring
  have hwp_sum :
      sumN B (fun b => (kc b * H b) * (ka b * U b)) =
      sumN B (fun b => (ka b * H b) * U b) := by
    apply sumN_ext
    intro b hb
    rw [hkc b hb]
    ring
  have hpp_sum :
      sumN B (fun b => (ka b * U b) ^ 2) =
      sumN B (fun b => (ka b) ^ 2 * (U b) ^ 2) := by
    apply sumN_ext
    intro b hb
    ring
  have hww : Step05_Qww B kc H = Step05_Qww_unit B H := by
    unfold Step05_Qww Step05_Qww_unit
    rw [hww_sum]
  have hwp : Step05_Qwp B kc ka H U = Step05_Qwp_trace B ka H U := by
    unfold Step05_Qwp Step05_Qwp_trace
    rw [hwp_sum]
  have hpp : Step05_Qpp_raw B ka U = Step05_Qpp B ka U := by
    unfold Step05_Qpp_raw Step05_Qpp
    rw [hpp_sum]
  have h00 : Step05_Qmat B kc ka H U 0 0 = Step05_Qww_unit B H := by
    dsimp only [Step05_Qmat, Step05_z, Step05_Qww_unit]
    apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
    apply sumN_ext
    intro b hb
    rw [hkc b hb]
    ring
  have h01 : Step05_Qmat B kc ka H U 0 1 = Step05_Qwp_trace B ka H U := by
    dsimp only [Step05_Qmat, Step05_z, Step05_Qwp_trace]
    apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
    apply sumN_ext
    intro b hb
    rw [hkc b hb]
    ring
  have h11 : Step05_Qmat B kc ka H U 1 1 = Step05_Qpp B ka U := by
    dsimp only [Step05_Qmat, Step05_z, Step05_Qpp]
    apply congrArg (fun x : ℝ => (1 / (B : ℝ)) * x)
    apply sumN_ext
    intro b hb
    ring
  exact ⟨hww, hwp, hpp, h00, h01, h11⟩

end V0020Cert

end
