import DMFTFoundations

noncomputable section

namespace V0165Cert

open DMFTFoundations

def Step05_qww (B : ℕ) (vw : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) ^ 2 *
    sumN B (fun b => sumN B (fun b' => vw b * K b b' * vw b'))

def Step05_qpp (B : ℕ) (vp : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) ^ 2 *
    sumN B (fun b => sumN B (fun b' => vp b * K b b' * vp b'))

def Step05_qwp (B : ℕ) (vw vp : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) ^ 2 *
    sumN B (fun b => sumN B (fun b' => vw b * K b b' * vp b'))

def Step05_qpw (B : ℕ) (vw vp : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) ^ 2 *
    sumN B (fun b => sumN B (fun b' => vp b * K b b' * vw b'))

def Step05_qsq (B : ℕ) (vw vp : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) ^ 2 *
    sumN B (fun b => sumN B (fun b' =>
      (vw b + vp b) * K b b' * (vw b' + vp b')))

def Step05_qdiag (B : ℕ) (vw vp : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) ^ 2 *
    sumN B (fun b => (vw b + vp b) * K b b * (vw b + vp b))

def Step05_qdiag_expanded
    (B : ℕ) (eta_w eta_pi : ℝ) (z_w z_pi kc ka : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ) : ℝ :=
  (1 / (B : ℝ)) ^ 2 *
    sumN B (fun b =>
      K b b *
        (eta_w ^ 2 * (z_w b) ^ 2 * (kc b) ^ 2
          + 2 * (eta_w * eta_pi) * (z_w b * z_pi b) * (kc b * ka b)
          + eta_pi ^ 2 * (z_pi b) ^ 2 * (ka b) ^ 2))

theorem v0165_ngq_step05_trace_Q_parameters
    (B : ℕ) (hB : 0 < B) (eta_w eta_pi : ℝ)
    (z_w z_pi kc ka : ℕ → ℝ)
    (K : ℕ → ℕ → ℝ)
    (vw vp : ℕ → ℝ)
    (hvw : ∀ b, vw b = eta_w * z_w b * kc b)
    (hvp : ∀ b, vp b = eta_pi * z_pi b * ka b)
    (hK : ∀ i j : ℕ, i < B → j < B → K i j = K j i) :
    (Step05_qww B vw K
        + 2 * Step05_qwp B vw vp K
        + Step05_qpp B vp K
      = Step05_qsq B vw vp K)
    ∧ (Step05_qwp B vw vp K = Step05_qpw B vw vp K)
    ∧ (Step05_qdiag B vw vp K
      = Step05_qdiag_expanded B eta_w eta_pi z_w z_pi kc ka K) := by
  have hwp :
      Step05_qwp B vw vp K = Step05_qpw B vw vp K := by
    dsimp only [Step05_qwp, Step05_qpw]
    have hcomm :
        sumN B (fun i => sumN B (fun j => vw i * K i j * vp j))
          = sumN B (fun j => sumN B (fun i => vw i * K i j * vp j)) :=
      sumN_comm B B (fun i j => vw i * K i j * vp j)
    have hrelabel :
        sumN B (fun j => sumN B (fun i => vw i * K i j * vp j))
          = sumN B (fun j => sumN B (fun i => vp j * K j i * vw i)) := by
      apply sumN_ext
      intro j hj
      apply sumN_ext
      intro i hi
      rw [hK i j hi hj]
      ring
    have hsum :
        sumN B (fun i => sumN B (fun j => vw i * K i j * vp j))
          = sumN B (fun i => sumN B (fun j => vp i * K i j * vw j)) :=
      Eq.trans hcomm hrelabel
    exact congrArg (fun x : ℝ => (1 / (B : ℝ)) ^ 2 * x) hsum
  have hfour :
      Step05_qww B vw K
        + Step05_qwp B vw vp K
        + Step05_qpw B vw vp K
        + Step05_qpp B vp K
      = Step05_qsq B vw vp K := by
    dsimp only [Step05_qww, Step05_qwp, Step05_qpw, Step05_qpp, Step05_qsq]
    have h_sum4 : ∀ (f1 f2 f3 f4 : ℕ → ℝ),
        sumN B (fun i => f1 i + f2 i + f3 i + f4 i)
          = sumN B f1 + sumN B f2 + sumN B f3 + sumN B f4 := by
      intro f1 f2 f3 f4
      calc
        sumN B (fun i => f1 i + f2 i + f3 i + f4 i)
            = sumN B (fun i => (f1 i + f2 i) + (f3 i + f4 i)) := by
              apply sumN_ext
              intro i hi
              ring
        _ = sumN B (fun i => f1 i + f2 i)
              + sumN B (fun i => f3 i + f4 i) :=
              sumN_plus B (fun i => f1 i + f2 i) (fun i => f3 i + f4 i)
        _ = (sumN B f1 + sumN B f2) + (sumN B f3 + sumN B f4) := by
              rw [sumN_plus B f1 f2, sumN_plus B f3 f4]
        _ = sumN B f1 + sumN B f2 + sumN B f3 + sumN B f4 := by
              ring
    have h_inner : ∀ i, i < B →
        sumN B (fun j => (vw i + vp i) * K i j * (vw j + vp j))
          = sumN B (fun j => vw i * K i j * vw j)
            + sumN B (fun j => vw i * K i j * vp j)
            + sumN B (fun j => vp i * K i j * vw j)
            + sumN B (fun j => vp i * K i j * vp j) := by
      intro i hi
      calc
        sumN B (fun j => (vw i + vp i) * K i j * (vw j + vp j))
            = sumN B (fun j =>
                vw i * K i j * vw j + vw i * K i j * vp j
                + vp i * K i j * vw j + vp i * K i j * vp j) := by
              apply sumN_ext
              intro j hj
              ring
        _ = sumN B (fun j => vw i * K i j * vw j)
              + sumN B (fun j => vw i * K i j * vp j)
              + sumN B (fun j => vp i * K i j * vw j)
              + sumN B (fun j => vp i * K i j * vp j) :=
              h_sum4 (fun j => vw i * K i j * vw j)
                     (fun j => vw i * K i j * vp j)
                     (fun j => vp i * K i j * vw j)
                     (fun j => vp i * K i j * vp j)
    have h_double :
        sumN B (fun i => sumN B (fun j => (vw i + vp i) * K i j * (vw j + vp j)))
          = sumN B (fun i => sumN B (fun j => vw i * K i j * vw j))
            + sumN B (fun i => sumN B (fun j => vw i * K i j * vp j))
            + sumN B (fun i => sumN B (fun j => vp i * K i j * vw j))
            + sumN B (fun i => sumN B (fun j => vp i * K i j * vp j)) := by
      calc
        sumN B (fun i => sumN B (fun j => (vw i + vp i) * K i j * (vw j + vp j)))
            = sumN B (fun i =>
                sumN B (fun j => vw i * K i j * vw j)
                + sumN B (fun j => vw i * K i j * vp j)
                + sumN B (fun j => vp i * K i j * vw j)
                + sumN B (fun j => vp i * K i j * vp j)) := by
              apply sumN_ext
              intro i hi
              exact h_inner i hi
        _ = sumN B (fun i => sumN B (fun j => vw i * K i j * vw j))
              + sumN B (fun i => sumN B (fun j => vw i * K i j * vp j))
              + sumN B (fun i => sumN B (fun j => vp i * K i j * vw j))
              + sumN B (fun i => sumN B (fun j => vp i * K i j * vp j)) :=
              h_sum4
                (fun i => sumN B (fun j => vw i * K i j * vw j))
                (fun i => sumN B (fun j => vw i * K i j * vp j))
                (fun i => sumN B (fun j => vp i * K i j * vw j))
                (fun i => sumN B (fun j => vp i * K i j * vp j))
    rw [h_double]
    ring
  have hdiag :
      Step05_qdiag B vw vp K
        = Step05_qdiag_expanded B eta_w eta_pi z_w z_pi kc ka K := by
    dsimp only [Step05_qdiag, Step05_qdiag_expanded]
    apply congrArg (fun x : ℝ => (1 / (B : ℝ)) ^ 2 * x)
    apply sumN_ext
    intro b hb
    simp only [hvw b, hvp b]
    ring
  constructor
  · calc
      Step05_qww B vw K
          + 2 * Step05_qwp B vw vp K
          + Step05_qpp B vp K
          = Step05_qww B vw K
            + Step05_qwp B vw vp K
            + Step05_qpw B vw vp K
            + Step05_qpp B vp K := by
              rw [← hwp]
              ring
      _ = Step05_qsq B vw vp K := hfour
  · constructor
    · exact hwp
    · exact hdiag

end V0165Cert

end
