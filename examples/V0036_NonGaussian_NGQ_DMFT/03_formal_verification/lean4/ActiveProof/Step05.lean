import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

theorem v0036_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka ceta : ℝ)
    (a b e : ℕ → ℝ) (P : ℕ → ℕ → ℝ) :
    (kc ^ 2 / (B : ℝ) ^ 2) * sumN B (fun i => sumN B (fun j => P i j * a i * a j))
      = (1 / (B : ℝ) ^ 2) * sumN B (fun i => sumN B (fun j => P i j * (kc * a i) * (kc * a j))) ∧
    (ka ^ 2 / (B : ℝ) ^ 2) * sumN B (fun i => sumN B (fun j => P i j * b i * b j))
      = (1 / (B : ℝ) ^ 2) * sumN B (fun i => sumN B (fun j => P i j * (ka * b i) * (ka * b j))) ∧
    ((kc * ka) / (B : ℝ) ^ 2) * sumN B (fun i => sumN B (fun j => P i j * a i * b j))
      = (1 / (B : ℝ) ^ 2) * sumN B (fun i => sumN B (fun j => P i j * (kc * a i) * (ka * b j))) ∧
    ((kc * ceta) / (B : ℝ) ^ 2) * sumN B (fun i => sumN B (fun j => P i j * a i * e j))
      = (1 / (B : ℝ) ^ 2) * sumN B (fun i => sumN B (fun j => P i j * (kc * a i) * (ceta * e j))) ∧
    (ceta ^ 2 / (B : ℝ) ^ 2) * sumN B (fun i => sumN B (fun j => P i j * e i * e j))
      = (1 / (B : ℝ) ^ 2) * sumN B (fun i => sumN B (fun j => P i j * (ceta * e i) * (ceta * e j))) := by
  constructor
  · have h_inner : ∀ i, sumN B (fun j => P i j * (kc * a i) * (kc * a j))
          = kc ^ 2 * sumN B (fun j => P i j * a i * a j) := by
      intro i
      calc
        sumN B (fun j => P i j * (kc * a i) * (kc * a j))
            = sumN B (fun j => kc ^ 2 * (P i j * a i * a j)) := by
              apply sumN_ext
              intro j hj
              ring
        _ = kc ^ 2 * sumN B (fun j => P i j * a i * a j) := by
              rw [sumN_scale_l]
    have h_outer : sumN B (fun i => sumN B (fun j => P i j * (kc * a i) * (kc * a j)))
          = kc ^ 2 * sumN B (fun i => sumN B (fun j => P i j * a i * a j)) := by
      calc
        sumN B (fun i => sumN B (fun j => P i j * (kc * a i) * (kc * a j)))
            = sumN B (fun i => kc ^ 2 * sumN B (fun j => P i j * a i * a j)) := by
              apply sumN_ext
              intro i hi
              exact h_inner i
        _ = kc ^ 2 * sumN B (fun i => sumN B (fun j => P i j * a i * a j)) := by
              rw [sumN_scale_l]
    rw [h_outer]
    ring
  · constructor
    · have h_inner : ∀ i, sumN B (fun j => P i j * (ka * b i) * (ka * b j))
            = ka ^ 2 * sumN B (fun j => P i j * b i * b j) := by
        intro i
        calc
          sumN B (fun j => P i j * (ka * b i) * (ka * b j))
              = sumN B (fun j => ka ^ 2 * (P i j * b i * b j)) := by
                apply sumN_ext
                intro j hj
                ring
          _ = ka ^ 2 * sumN B (fun j => P i j * b i * b j) := by
                rw [sumN_scale_l]
      have h_outer : sumN B (fun i => sumN B (fun j => P i j * (ka * b i) * (ka * b j)))
            = ka ^ 2 * sumN B (fun i => sumN B (fun j => P i j * b i * b j)) := by
        calc
          sumN B (fun i => sumN B (fun j => P i j * (ka * b i) * (ka * b j)))
              = sumN B (fun i => ka ^ 2 * sumN B (fun j => P i j * b i * b j)) := by
                apply sumN_ext
                intro i hi
                exact h_inner i
          _ = ka ^ 2 * sumN B (fun i => sumN B (fun j => P i j * b i * b j)) := by
                rw [sumN_scale_l]
      rw [h_outer]
      ring
    · constructor
      · have h_inner : ∀ i, sumN B (fun j => P i j * (kc * a i) * (ka * b j))
              = (kc * ka) * sumN B (fun j => P i j * a i * b j) := by
          intro i
          calc
            sumN B (fun j => P i j * (kc * a i) * (ka * b j))
                = sumN B (fun j => (kc * ka) * (P i j * a i * b j)) := by
                  apply sumN_ext
                  intro j hj
                  ring
            _ = (kc * ka) * sumN B (fun j => P i j * a i * b j) := by
                  rw [sumN_scale_l]
        have h_outer : sumN B (fun i => sumN B (fun j => P i j * (kc * a i) * (ka * b j)))
              = (kc * ka) * sumN B (fun i => sumN B (fun j => P i j * a i * b j)) := by
          calc
            sumN B (fun i => sumN B (fun j => P i j * (kc * a i) * (ka * b j)))
                = sumN B (fun i => (kc * ka) * sumN B (fun j => P i j * a i * b j)) := by
                  apply sumN_ext
                  intro i hi
                  exact h_inner i
            _ = (kc * ka) * sumN B (fun i => sumN B (fun j => P i j * a i * b j)) := by
                  rw [sumN_scale_l]
        rw [h_outer]
        ring
      · constructor
        · have h_inner : ∀ i, sumN B (fun j => P i j * (kc * a i) * (ceta * e j))
                = (kc * ceta) * sumN B (fun j => P i j * a i * e j) := by
            intro i
            calc
              sumN B (fun j => P i j * (kc * a i) * (ceta * e j))
                  = sumN B (fun j => (kc * ceta) * (P i j * a i * e j)) := by
                    apply sumN_ext
                    intro j hj
                    ring
              _ = (kc * ceta) * sumN B (fun j => P i j * a i * e j) := by
                    rw [sumN_scale_l]
          have h_outer : sumN B (fun i => sumN B (fun j => P i j * (kc * a i) * (ceta * e j)))
                = (kc * ceta) * sumN B (fun i => sumN B (fun j => P i j * a i * e j)) := by
            calc
              sumN B (fun i => sumN B (fun j => P i j * (kc * a i) * (ceta * e j)))
                  = sumN B (fun i => (kc * ceta) * sumN B (fun j => P i j * a i * e j)) := by
                    apply sumN_ext
                    intro i hi
                    exact h_inner i
              _ = (kc * ceta) * sumN B (fun i => sumN B (fun j => P i j * a i * e j)) := by
                    rw [sumN_scale_l]
          rw [h_outer]
          ring
        · have h_inner : ∀ i, sumN B (fun j => P i j * (ceta * e i) * (ceta * e j))
                = ceta ^ 2 * sumN B (fun j => P i j * e i * e j) := by
            intro i
            calc
              sumN B (fun j => P i j * (ceta * e i) * (ceta * e j))
                  = sumN B (fun j => ceta ^ 2 * (P i j * e i * e j)) := by
                    apply sumN_ext
                    intro j hj
                    ring
              _ = ceta ^ 2 * sumN B (fun j => P i j * e i * e j) := by
                    rw [sumN_scale_l]
          have h_outer : sumN B (fun i => sumN B (fun j => P i j * (ceta * e i) * (ceta * e j)))
                = ceta ^ 2 * sumN B (fun i => sumN B (fun j => P i j * e i * e j)) := by
            calc
              sumN B (fun i => sumN B (fun j => P i j * (ceta * e i) * (ceta * e j)))
                  = sumN B (fun i => ceta ^ 2 * sumN B (fun j => P i j * e i * e j)) := by
                    apply sumN_ext
                    intro i hi
                    exact h_inner i
              _ = ceta ^ 2 * sumN B (fun i => sumN B (fun j => P i j * e i * e j)) := by
                    rw [sumN_scale_l]
          rw [h_outer]
          ring

end V0036Cert
