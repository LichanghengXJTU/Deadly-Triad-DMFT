import DMFTFoundations

noncomputable section

namespace V0124Cert

open DMFTFoundations

def step05_uW (F rho Delta : ℕ → ℝ) : Vec :=
  fun b => F b * rho b * Delta b

def step05_uPi (ka sig_pi2 : ℝ) (k0 rho Delta R : ℕ → ℝ) : Vec :=
  fun b => ka * k0 b * rho b * Delta b * R b / sig_pi2

def step05_Q (B : ℕ) (u v : Vec) : ℝ :=
  (1 / (B : ℝ)) * sumN B (fun b => u b * v b)

theorem v0124_ngq_step05_trace_Q_parameters
    (B : ℕ) (ka sig_pi2 : ℝ)
    (F k0 rho Delta R : ℕ → ℝ)
    (hB : 0 < B) (hka : 0 < ka) (hsig : 0 < sig_pi2) :
    step05_Q B (step05_uW F rho Delta) (step05_uW F rho Delta) =
      (1 / (B : ℝ)) * sumN B (fun b => F b ^ 2 * rho b ^ 2 * Delta b ^ 2) ∧
    step05_Q B (step05_uPi ka sig_pi2 k0 rho Delta R) (step05_uPi ka sig_pi2 k0 rho Delta R) =
      (ka ^ 2 / (B : ℝ)) *
        sumN B (fun b => k0 b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b ^ 2 / (sig_pi2 ^ 2)) ∧
    step05_Q B (step05_uW F rho Delta) (step05_uPi ka sig_pi2 k0 rho Delta R) =
      (ka / (B : ℝ)) *
        sumN B (fun b => F b * k0 b * rho b ^ 2 * Delta b ^ 2 * R b / sig_pi2) := by
  have hs : sig_pi2 ≠ 0 := ne_of_gt hsig
  have hww :
      sumN B (fun b => step05_uW F rho Delta b * step05_uW F rho Delta b) =
        sumN B (fun b => F b ^ 2 * rho b ^ 2 * Delta b ^ 2) := by
    apply sumN_ext
    intro b _
    unfold step05_uW
    ring
  have hpipi :
      sumN B (fun b => step05_uPi ka sig_pi2 k0 rho Delta R b *
          step05_uPi ka sig_pi2 k0 rho Delta R b) =
        sumN B (fun b =>
          ka ^ 2 * (k0 b ^ 2 * rho b ^ 2 * Delta b ^ 2 * R b ^ 2 / (sig_pi2 ^ 2))) := by
    apply sumN_ext
    intro b _
    unfold step05_uPi
    field_simp [hs]
    ring
  have hwpi :
      sumN B (fun b => step05_uW F rho Delta b *
          step05_uPi ka sig_pi2 k0 rho Delta R b) =
        sumN B (fun b => ka * (F b * k0 b * rho b ^ 2 * Delta b ^ 2 * R b / sig_pi2)) := by
    apply sumN_ext
    intro b _
    unfold step05_uW step05_uPi
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold step05_Q
    rw [hww]
  · unfold step05_Q
    rw [hpipi, sumN_scale_l]
    ring
  · unfold step05_Q
    rw [hwpi, sumN_scale_l]
    ring

end V0124Cert
