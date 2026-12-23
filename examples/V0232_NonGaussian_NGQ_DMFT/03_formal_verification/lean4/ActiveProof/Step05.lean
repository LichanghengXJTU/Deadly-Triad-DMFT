import DMFTFoundations

noncomputable section

namespace V0232Cert

open DMFTFoundations

theorem v0232_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka : ℝ)
    (K : Mat) (Ftilde atilde : Vec) :
    ((1 / (B : ℝ)) *
        sumN B (fun b => sumN B (fun b' =>
          K b b' * (kc * Ftilde b) * (kc * Ftilde b')))) =
      kc ^ 2 * ((1 / (B : ℝ)) *
        sumN B (fun b => sumN B (fun b' =>
          K b b' * Ftilde b * Ftilde b'))) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b => sumN B (fun b' =>
          K b b' * (ka * atilde b) * (ka * atilde b')))) =
      ka ^ 2 * ((1 / (B : ℝ)) *
        sumN B (fun b => sumN B (fun b' =>
          K b b' * atilde b * atilde b'))) ∧
    ((1 / (B : ℝ)) *
        sumN B (fun b => sumN B (fun b' =>
          K b b' * (kc * Ftilde b) * (ka * atilde b')))) =
      (kc * ka) * ((1 / (B : ℝ)) *
        sumN B (fun b => sumN B (fun b' =>
          K b b' * Ftilde b * atilde b'))) := by
  have hww_inner : ∀ b : ℕ,
      sumN B (fun b' => K b b' * (kc * Ftilde b) * (kc * Ftilde b')) =
        kc ^ 2 * sumN B (fun b' => K b b' * Ftilde b * Ftilde b') := by
    intro b
    rw [← sumN_scale_l B (kc ^ 2) (fun b' => K b b' * Ftilde b * Ftilde b')]
    apply sumN_ext
    intro b' hb'
    ring
  have hww_sum :
      sumN B (fun b => sumN B (fun b' =>
        K b b' * (kc * Ftilde b) * (kc * Ftilde b'))) =
      kc ^ 2 * sumN B (fun b => sumN B (fun b' =>
        K b b' * Ftilde b * Ftilde b')) := by
    calc
      sumN B (fun b => sumN B (fun b' =>
          K b b' * (kc * Ftilde b) * (kc * Ftilde b'))) =
          sumN B (fun b => kc ^ 2 * sumN B (fun b' =>
            K b b' * Ftilde b * Ftilde b')) := by
            apply sumN_ext
            intro b hb
            exact hww_inner b
      _ = kc ^ 2 * sumN B (fun b => sumN B (fun b' =>
            K b b' * Ftilde b * Ftilde b')) := by
            exact sumN_scale_l B (kc ^ 2) (fun b =>
              sumN B (fun b' => K b b' * Ftilde b * Ftilde b'))
  have hww :
      (1 / (B : ℝ)) * sumN B (fun b => sumN B (fun b' =>
        K b b' * (kc * Ftilde b) * (kc * Ftilde b'))) =
      kc ^ 2 * ((1 / (B : ℝ)) * sumN B (fun b => sumN B (fun b' =>
        K b b' * Ftilde b * Ftilde b'))) := by
    rw [hww_sum]
    ring

  have hpp_inner : ∀ b : ℕ,
      sumN B (fun b' => K b b' * (ka * atilde b) * (ka * atilde b')) =
        ka ^ 2 * sumN B (fun b' => K b b' * atilde b * atilde b') := by
    intro b
    rw [← sumN_scale_l B (ka ^ 2) (fun b' => K b b' * atilde b * atilde b')]
    apply sumN_ext
    intro b' hb'
    ring
  have hpp_sum :
      sumN B (fun b => sumN B (fun b' =>
        K b b' * (ka * atilde b) * (ka * atilde b'))) =
      ka ^ 2 * sumN B (fun b => sumN B (fun b' =>
        K b b' * atilde b * atilde b')) := by
    calc
      sumN B (fun b => sumN B (fun b' =>
          K b b' * (ka * atilde b) * (ka * atilde b'))) =
          sumN B (fun b => ka ^ 2 * sumN B (fun b' =>
            K b b' * atilde b * atilde b')) := by
            apply sumN_ext
            intro b hb
            exact hpp_inner b
      _ = ka ^ 2 * sumN B (fun b => sumN B (fun b' =>
            K b b' * atilde b * atilde b')) := by
            exact sumN_scale_l B (ka ^ 2) (fun b =>
              sumN B (fun b' => K b b' * atilde b * atilde b'))
  have hpp :
      (1 / (B : ℝ)) * sumN B (fun b => sumN B (fun b' =>
        K b b' * (ka * atilde b) * (ka * atilde b'))) =
      ka ^ 2 * ((1 / (B : ℝ)) * sumN B (fun b => sumN B (fun b' =>
        K b b' * atilde b * atilde b'))) := by
    rw [hpp_sum]
    ring

  have hwp_inner : ∀ b : ℕ,
      sumN B (fun b' => K b b' * (kc * Ftilde b) * (ka * atilde b')) =
        (kc * ka) * sumN B (fun b' => K b b' * Ftilde b * atilde b') := by
    intro b
    rw [← sumN_scale_l B (kc * ka) (fun b' => K b b' * Ftilde b * atilde b')]
    apply sumN_ext
    intro b' hb'
    ring
  have hwp_sum :
      sumN B (fun b => sumN B (fun b' =>
        K b b' * (kc * Ftilde b) * (ka * atilde b'))) =
      (kc * ka) * sumN B (fun b => sumN B (fun b' =>
        K b b' * Ftilde b * atilde b')) := by
    calc
      sumN B (fun b => sumN B (fun b' =>
          K b b' * (kc * Ftilde b) * (ka * atilde b'))) =
          sumN B (fun b => (kc * ka) * sumN B (fun b' =>
            K b b' * Ftilde b * atilde b')) := by
            apply sumN_ext
            intro b hb
            exact hwp_inner b
      _ = (kc * ka) * sumN B (fun b => sumN B (fun b' =>
            K b b' * Ftilde b * atilde b')) := by
            exact sumN_scale_l B (kc * ka) (fun b =>
              sumN B (fun b' => K b b' * Ftilde b * atilde b'))
  have hwp :
      (1 / (B : ℝ)) * sumN B (fun b => sumN B (fun b' =>
        K b b' * (kc * Ftilde b) * (ka * atilde b'))) =
      (kc * ka) * ((1 / (B : ℝ)) * sumN B (fun b => sumN B (fun b' =>
        K b b' * Ftilde b * atilde b'))) := by
    rw [hwp_sum]
    ring

  exact ⟨hww, hpp, hwp⟩

end V0232Cert
