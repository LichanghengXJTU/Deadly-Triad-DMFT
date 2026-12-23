import DMFTFoundations

noncomputable section

namespace V0234Cert

open DMFTFoundations

theorem v0234_ngq_step05_trace_Q_parameters
    (B : ℕ) (kc ka rho Delta R iNext fCur fNext : Vec)
    (gamma sig_pi2 : ℝ)
    (hSig : sig_pi2 ≠ 0) :
    (((1 / (B : ℝ)) *
        sumN B (fun b => (kc b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2)) =
      ((1 / (B : ℝ)) *
        sumN B (fun b => (kc b * (rho b * Delta b)) * (kc b * (rho b * Delta b))))) ∧
    (((1 / (B : ℝ)) *
        sumN B (fun b => (ka b) ^ 2 * (rho b) ^ 2 * (Delta b) ^ 2 * (R b) ^ 2 / (sig_pi2 ^ 2))) =
      ((1 / (B : ℝ)) *
        sumN B (fun b =>
          (ka b * (rho b * Delta b * R b / sig_pi2)) *
            (ka b * (rho b * Delta b * R b / sig_pi2))))) ∧
    (((1 / (B : ℝ)) *
        sumN B (fun b => kc b * ka b * (rho b) ^ 2 * (Delta b) ^ 2 * R b / sig_pi2)) =
      ((1 / (B : ℝ)) *
        sumN B (fun b =>
          (kc b * (rho b * Delta b)) *
            (ka b * (rho b * Delta b * R b / sig_pi2))))) ∧
    (((1 / (B : ℝ)) *
        sumN B (fun b =>
          (iNext b + gamma * rho b * fCur b - fNext b) *
            (iNext b + gamma * rho b * fCur b - fNext b))) =
      ((1 / (B : ℝ)) *
        sumN B (fun b =>
          (iNext b - fNext b) ^ 2 +
            2 * gamma * rho b * fCur b * (iNext b - fNext b) +
              gamma ^ 2 * (rho b) ^ 2 * (fCur b) ^ 2))) ∧
    (((1 / (B : ℝ)) *
        sumN B (fun b =>
          kc b * rho b * Delta b *
            (iNext b + gamma * rho b * fCur b - fNext b))) =
      ((1 / (B : ℝ)) *
        sumN B (fun b =>
          kc b * rho b * Delta b * (iNext b - fNext b) +
            gamma * kc b * (rho b) ^ 2 * Delta b * fCur b))) ∧
    (((1 / (B : ℝ)) *
        sumN B (fun b =>
          ka b * rho b * Delta b * R b *
            (iNext b + gamma * rho b * fCur b - fNext b) / sig_pi2)) =
      ((1 / (B : ℝ)) *
        sumN B (fun b =>
          (ka b * rho b * Delta b * R b * (iNext b - fNext b) +
              gamma * ka b * (rho b) ^ 2 * Delta b * R b * fCur b) / sig_pi2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine congrArg (fun x : ℝ => (1 / (B : ℝ)) * x) ?_
    apply sumN_ext
    intro b hb
    dsimp only
    ring
  · refine congrArg (fun x : ℝ => (1 / (B : ℝ)) * x) ?_
    apply sumN_ext
    intro b hb
    dsimp only
    field_simp [hSig]
    ring
  · refine congrArg (fun x : ℝ => (1 / (B : ℝ)) * x) ?_
    apply sumN_ext
    intro b hb
    dsimp only
    field_simp [hSig]
    ring
  · refine congrArg (fun x : ℝ => (1 / (B : ℝ)) * x) ?_
    apply sumN_ext
    intro b hb
    dsimp only
    have h38 :=
      eq38_learned_4sector_coupled_second_moment_expansion
        1 1 1 sig_pi2 (kc b) (ka b) (rho b) (Delta b) (R b)
        (iNext b) (fCur b) (fNext b) gamma hSig
    dsimp only at h38
    have h1 := h38.1
    ring_nf at h1 ⊢
  · refine congrArg (fun x : ℝ => (1 / (B : ℝ)) * x) ?_
    apply sumN_ext
    intro b hb
    dsimp only
    ring
  · refine congrArg (fun x : ℝ => (1 / (B : ℝ)) * x) ?_
    apply sumN_ext
    intro b hb
    dsimp only
    field_simp [hSig]
    ring

end V0234Cert
