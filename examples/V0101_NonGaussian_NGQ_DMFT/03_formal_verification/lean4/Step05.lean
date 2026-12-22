import DMFTFoundations

noncomputable section

namespace V0101Cert

open DMFTFoundations

def Step05_G (F rho Delta : Vec) (b : ℕ) : ℝ :=
  F b * rho b * Delta b

def Step05_Rratio (R : Vec) (sig_pi2 : ℝ) (b : ℕ) : ℝ :=
  R b / sig_pi2

def Step05_F_w (kc : ℝ) (F rho Delta : Vec) (b : ℕ) : ℝ :=
  kc * Step05_G F rho Delta b

def Step05_F_pi (ka : ℝ) (sig_pi2 : ℝ) (F rho Delta R : Vec) (b : ℕ) : ℝ :=
  ka * (Step05_G F rho Delta b * Step05_Rratio R sig_pi2 b)

def Step05_Kstar (x : Vec) (s : ℕ → ℕ) (b d : ℕ) : ℝ :=
  1 + x (s b) * x (s d) + (if s b = s d then (1 : ℝ) else 0)

def Step05_Qww (B : ℕ) (kc : ℝ) (F rho Delta x : Vec) (s : ℕ → ℕ) : ℝ :=
  (1 / (B : ℝ) ^ 2) *
    sumN B (fun b => sumN B (fun d =>
      Step05_F_w kc F rho Delta b *
        Step05_F_w kc F rho Delta d *
          Step05_Kstar x s b d))

def Step05_Qpipi (B : ℕ) (ka sig_pi2 : ℝ) (F rho Delta R x : Vec) (s : ℕ → ℕ) : ℝ :=
  (1 / (B : ℝ) ^ 2) *
    sumN B (fun b => sumN B (fun d =>
      Step05_F_pi ka sig_pi2 F rho Delta R b *
        Step05_F_pi ka sig_pi2 F rho Delta R d *
          Step05_Kstar x s b d))

def Step05_Qwpi (B : ℕ) (kc ka sig_pi2 : ℝ) (F rho Delta R x : Vec) (s : ℕ → ℕ) : ℝ :=
  (1 / (B : ℝ) ^ 2) *
    sumN B (fun b => sumN B (fun d =>
      Step05_F_w kc F rho Delta b *
        Step05_F_pi ka sig_pi2 F rho Delta R d *
          Step05_Kstar x s b d))

def Step05_Qtot (B : ℕ) (kc ka sig_pi2 : ℝ) (F rho Delta R x : Vec) (s : ℕ → ℕ) : ℝ :=
  Step05_Qww B kc F rho Delta x s +
    2 * Step05_Qwpi B kc ka sig_pi2 F rho Delta R x s +
      Step05_Qpipi B ka sig_pi2 F rho Delta R x s

private theorem Step05_double_sum_factor
    (B : ℕ) (c1 c2 : ℝ) (u v : Vec) (K : ℕ → ℕ → ℝ) :
    sumN B (fun b => sumN B (fun d => (c1 * u b) * (c2 * v d) * K b d)) =
      (c1 * c2) * sumN B (fun b => sumN B (fun d => u b * v d * K b d)) := by
  have hinner : ∀ b : ℕ,
      sumN B (fun d => (c1 * u b) * (c2 * v d) * K b d) =
        (c1 * c2) * sumN B (fun d => u b * v d * K b d) := by
    intro b
    calc
      sumN B (fun d => (c1 * u b) * (c2 * v d) * K b d)
          = sumN B (fun d => (c1 * c2) * (u b * v d * K b d)) := by
              apply sumN_ext
              intro d hd
              ring
      _ = (c1 * c2) * sumN B (fun d => u b * v d * K b d) := by
              exact sumN_scale_l B (c1 * c2) (fun d => u b * v d * K b d)
  calc
    sumN B (fun b => sumN B (fun d => (c1 * u b) * (c2 * v d) * K b d))
        = sumN B (fun b => (c1 * c2) * sumN B (fun d => u b * v d * K b d)) := by
            apply sumN_ext
            intro b hb
            exact hinner b
    _ = (c1 * c2) * sumN B (fun b => sumN B (fun d => u b * v d * K b d)) := by
            exact sumN_scale_l B (c1 * c2)
              (fun b => sumN B (fun d => u b * v d * K b d))

theorem v0101_ngq_step05_trace_Q_parameters
    (B : ℕ) (hB : 0 < B)
    (kc ka sig_pi2 : ℝ) (hsig : sig_pi2 ≠ 0)
    (F rho Delta R x : Vec) (s : ℕ → ℕ) :
    Step05_Qww B kc F rho Delta x s =
      (kc ^ 2 / (B : ℝ) ^ 2) *
        sumN B (fun b => sumN B (fun d =>
          Step05_G F rho Delta b * Step05_G F rho Delta d *
            Step05_Kstar x s b d)) ∧
    Step05_Qpipi B ka sig_pi2 F rho Delta R x s =
      (ka ^ 2 / (B : ℝ) ^ 2) *
        sumN B (fun b => sumN B (fun d =>
          (Step05_G F rho Delta b * Step05_Rratio R sig_pi2 b) *
          (Step05_G F rho Delta d * Step05_Rratio R sig_pi2 d) *
            Step05_Kstar x s b d)) ∧
    Step05_Qwpi B kc ka sig_pi2 F rho Delta R x s =
      ((kc * ka) / (B : ℝ) ^ 2) *
        sumN B (fun b => sumN B (fun d =>
          Step05_G F rho Delta b *
            (Step05_G F rho Delta d * Step05_Rratio R sig_pi2 d) *
              Step05_Kstar x s b d)) ∧
    Step05_Qtot B kc ka sig_pi2 F rho Delta R x s =
      (kc ^ 2 / (B : ℝ) ^ 2) *
        sumN B (fun b => sumN B (fun d =>
          Step05_G F rho Delta b * Step05_G F rho Delta d *
            Step05_Kstar x s b d))
      + 2 * (((kc * ka) / (B : ℝ) ^ 2) *
        sumN B (fun b => sumN B (fun d =>
          Step05_G F rho Delta b *
            (Step05_G F rho Delta d * Step05_Rratio R sig_pi2 d) *
              Step05_Kstar x s b d)))
      + (ka ^ 2 / (B : ℝ) ^ 2) *
        sumN B (fun b => sumN B (fun d =>
          (Step05_G F rho Delta b * Step05_Rratio R sig_pi2 b) *
          (Step05_G F rho Delta d * Step05_Rratio R sig_pi2 d) *
            Step05_Kstar x s b d)) := by
  have hww :
      Step05_Qww B kc F rho Delta x s =
        (kc ^ 2 / (B : ℝ) ^ 2) *
          sumN B (fun b => sumN B (fun d =>
            Step05_G F rho Delta b * Step05_G F rho Delta d *
              Step05_Kstar x s b d)) := by
    unfold Step05_Qww Step05_F_w
    have hfac := Step05_double_sum_factor B kc kc
      (fun b => Step05_G F rho Delta b)
      (fun d => Step05_G F rho Delta d)
      (fun b d => Step05_Kstar x s b d)
    rw [hfac]
    ring
  have hpp :
      Step05_Qpipi B ka sig_pi2 F rho Delta R x s =
        (ka ^ 2 / (B : ℝ) ^ 2) *
          sumN B (fun b => sumN B (fun d =>
            (Step05_G F rho Delta b * Step05_Rratio R sig_pi2 b) *
            (Step05_G F rho Delta d * Step05_Rratio R sig_pi2 d) *
              Step05_Kstar x s b d)) := by
    unfold Step05_Qpipi Step05_F_pi
    have hfac := Step05_double_sum_factor B ka ka
      (fun b => Step05_G F rho Delta b * Step05_Rratio R sig_pi2 b)
      (fun d => Step05_G F rho Delta d * Step05_Rratio R sig_pi2 d)
      (fun b d => Step05_Kstar x s b d)
    rw [hfac]
    ring
  have hwp :
      Step05_Qwpi B kc ka sig_pi2 F rho Delta R x s =
        ((kc * ka) / (B : ℝ) ^ 2) *
          sumN B (fun b => sumN B (fun d =>
            Step05_G F rho Delta b *
              (Step05_G F rho Delta d * Step05_Rratio R sig_pi2 d) *
                Step05_Kstar x s b d)) := by
    unfold Step05_Qwpi Step05_F_w Step05_F_pi
    have hfac := Step05_double_sum_factor B kc ka
      (fun b => Step05_G F rho Delta b)
      (fun d => Step05_G F rho Delta d * Step05_Rratio R sig_pi2 d)
      (fun b d => Step05_Kstar x s b d)
    rw [hfac]
    ring
  exact ⟨hww, hpp, hwp, by
    simpa only [Step05_Qtot, hww, hwp, hpp]
  ⟩

end V0101Cert
