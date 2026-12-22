import DMFTFoundations

noncomputable section

namespace V0098Cert

open DMFTFoundations

def step05_alphaW (kc rho delta : ℕ → ℝ) (b : ℕ) : ℝ :=
  kc b * rho b * delta b

def step05_alphaPi (ka rho delta Ract : ℕ → ℝ) (sig_pi2 : ℝ) (b : ℕ) : ℝ :=
  ka b * rho b * delta b * Ract b / sig_pi2

def step05_Qww (B : ℕ) (K : ℕ → ℕ → ℝ) (kc rho delta : ℕ → ℝ) : ℝ :=
  sumN B (fun b => sumN B (fun d =>
    step05_alphaW kc rho delta b * step05_alphaW kc rho delta d * K b d))

def step05_Qpipi (B : ℕ) (K : ℕ → ℕ → ℝ) (ka rho delta Ract : ℕ → ℝ)
    (sig_pi2 : ℝ) : ℝ :=
  sumN B (fun b => sumN B (fun d =>
    step05_alphaPi ka rho delta Ract sig_pi2 b *
      step05_alphaPi ka rho delta Ract sig_pi2 d * K b d))

def step05_Qwpi (B : ℕ) (K : ℕ → ℕ → ℝ)
    (kc ka rho delta Ract : ℕ → ℝ) (sig_pi2 : ℝ) : ℝ :=
  sumN B (fun b => sumN B (fun d =>
    step05_alphaW kc rho delta b *
      step05_alphaPi ka rho delta Ract sig_pi2 d * K b d))

theorem v0098_ngq_step05_trace_Q_parameters
    (B : ℕ) (K : ℕ → ℕ → ℝ)
    (kc ka rho delta Ract : ℕ → ℝ)
    (sig_pi2 : ℝ) (hsig : sig_pi2 ≠ 0) :
    step05_Qww B K kc rho delta =
      sumN B (fun b => sumN B (fun d =>
        kc b * kc d * rho b * rho d * delta b * delta d * K b d)) ∧
    step05_Qpipi B K ka rho delta Ract sig_pi2 =
      sumN B (fun b => sumN B (fun d =>
        ka b * ka d * rho b * rho d * delta b * delta d *
          Ract b * Ract d / (sig_pi2 * sig_pi2) * K b d)) ∧
    step05_Qwpi B K kc ka rho delta Ract sig_pi2 =
      sumN B (fun b => sumN B (fun d =>
        kc b * ka d * rho b * rho d * delta b * delta d *
          Ract d / sig_pi2 * K b d)) := by
  constructor
  · unfold step05_Qww
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro d hd
    unfold step05_alphaW
    ring
  · constructor
    · unfold step05_Qpipi
      apply sumN_ext
      intro b hb
      apply sumN_ext
      intro d hd
      have hsig2 : sig_pi2 * sig_pi2 ≠ 0 := mul_ne_zero hsig hsig
      unfold step05_alphaPi
      field_simp [hsig, hsig2]
      all_goals try ring_nf
      all_goals try simp [hsig, hsig2]
    · unfold step05_Qwpi
      apply sumN_ext
      intro b hb
      apply sumN_ext
      intro d hd
      unfold step05_alphaW step05_alphaPi
      field_simp [hsig]
      all_goals try ring_nf
      all_goals try simp [hsig]

end V0098Cert
