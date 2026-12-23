import DMFTFoundations

noncomputable section

namespace V0231Cert

open DMFTFoundations

def step05_Kstar (s : ℕ → ℕ) (x : ℕ → ℝ) (b c : ℕ) : ℝ :=
  1 + x (s b) * x (s c) + (if s b = s c then (1 : ℝ) else 0)

def step05_kappa_w (F rho Delta : ℕ → ℝ) (b : ℕ) : ℝ :=
  F b * rho b * Delta b

def step05_kappa_pi (k0 rho Delta R : ℕ → ℝ) (sig_pi2 : ℝ) (b : ℕ) : ℝ :=
  k0 b * rho b * Delta b * R b / sig_pi2

def step05_Qww (B : ℕ) (F rho Delta : ℕ → ℝ) (s : ℕ → ℕ) (x : ℕ → ℝ) : ℝ :=
  (1 / ((B : ℝ) ^ 2)) *
    sumN B (fun b => sumN B (fun c =>
      step05_kappa_w F rho Delta b * step05_kappa_w F rho Delta c *
        step05_Kstar s x b c))

def step05_Qppi (B : ℕ) (k0 rho Delta R : ℕ → ℝ) (sig_pi2 : ℝ)
    (s : ℕ → ℕ) (x : ℕ → ℝ) : ℝ :=
  (1 / ((B : ℝ) ^ 2)) *
    sumN B (fun b => sumN B (fun c =>
      step05_kappa_pi k0 rho Delta R sig_pi2 b *
        step05_kappa_pi k0 rho Delta R sig_pi2 c *
        step05_Kstar s x b c))

def step05_Qwpi (B : ℕ) (F k0 rho Delta R : ℕ → ℝ) (sig_pi2 : ℝ)
    (s : ℕ → ℕ) (x : ℕ → ℝ) : ℝ :=
  (1 / ((2 : ℝ) * (B : ℝ) ^ 2)) *
    sumN B (fun b => sumN B (fun c =>
      (step05_kappa_w F rho Delta b *
          step05_kappa_pi k0 rho Delta R sig_pi2 c +
        step05_kappa_pi k0 rho Delta R sig_pi2 b *
          step05_kappa_w F rho Delta c) *
        step05_Kstar s x b c))

theorem v0231_ngq_step05_trace_Q_parameters
    (B : ℕ) (F rho Delta R k0 : ℕ → ℝ)
    (s : ℕ → ℕ) (x : ℕ → ℝ) (sig_pi2 : ℝ) :
    step05_Qww B F rho Delta s x =
      (1 / ((B : ℝ) ^ 2)) * sumN B (fun b => sumN B (fun c =>
        F b * F c * rho b * rho c * Delta b * Delta c *
          step05_Kstar s x b c)) ∧
    step05_Qppi B k0 rho Delta R sig_pi2 s x =
      (1 / ((B : ℝ) ^ 2)) * sumN B (fun b => sumN B (fun c =>
        (k0 b * rho b * Delta b * R b / sig_pi2) *
        (k0 c * rho c * Delta c * R c / sig_pi2) *
          step05_Kstar s x b c)) ∧
    step05_Qwpi B F k0 rho Delta R sig_pi2 s x =
      (1 / ((2 : ℝ) * (B : ℝ) ^ 2)) * sumN B (fun b => sumN B (fun c =>
        ((F b * rho b * Delta b) *
            (k0 c * rho c * Delta c * R c / sig_pi2) +
          (k0 b * rho b * Delta b * R b / sig_pi2) *
            (F c * rho c * Delta c)) *
          step05_Kstar s x b c)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold step05_Qww
    have h : sumN B (fun b => sumN B (fun c =>
          step05_kappa_w F rho Delta b * step05_kappa_w F rho Delta c *
            step05_Kstar s x b c)) =
        sumN B (fun b => sumN B (fun c =>
          F b * F c * rho b * rho c * Delta b * Delta c *
            step05_Kstar s x b c)) := by
      apply sumN_ext
      intro b hb
      apply sumN_ext
      intro c hc
      unfold step05_kappa_w
      ring
    rw [h]
  · unfold step05_Qppi
    have h : sumN B (fun b => sumN B (fun c =>
          step05_kappa_pi k0 rho Delta R sig_pi2 b *
            step05_kappa_pi k0 rho Delta R sig_pi2 c *
            step05_Kstar s x b c)) =
        sumN B (fun b => sumN B (fun c =>
          (k0 b * rho b * Delta b * R b / sig_pi2) *
          (k0 c * rho c * Delta c * R c / sig_pi2) *
            step05_Kstar s x b c)) := by
      apply sumN_ext
      intro b hb
      apply sumN_ext
      intro c hc
      unfold step05_kappa_pi
      rfl
    rw [h]
  · unfold step05_Qwpi
    have h : sumN B (fun b => sumN B (fun c =>
          (step05_kappa_w F rho Delta b *
              step05_kappa_pi k0 rho Delta R sig_pi2 c +
            step05_kappa_pi k0 rho Delta R sig_pi2 b *
              step05_kappa_w F rho Delta c) *
            step05_Kstar s x b c)) =
        sumN B (fun b => sumN B (fun c =>
          ((F b * rho b * Delta b) *
              (k0 c * rho c * Delta c * R c / sig_pi2) +
            (k0 b * rho b * Delta b * R b / sig_pi2) *
              (F c * rho c * Delta c)) *
            step05_Kstar s x b c)) := by
      apply sumN_ext
      intro b hb
      apply sumN_ext
      intro c hc
      unfold step05_kappa_w
      unfold step05_kappa_pi
      rfl
    rw [h]

end V0231Cert
