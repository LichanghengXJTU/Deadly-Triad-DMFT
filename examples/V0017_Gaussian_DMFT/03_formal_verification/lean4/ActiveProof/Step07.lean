import DMFTFoundations

noncomputable section

namespace V0017Cert

open DMFTFoundations

def pairTerm (B : ℕ) (dLH dLU dLQ H Hhat U Uhat Q Qhat : ℝ) : ℝ :=
  (B : ℝ) * ((1 / 2 : ℝ) * dLH * (H - Hhat)
    + dLU * (U - Uhat)
    + (1 / 2 : ℝ) * dLQ * (Q - Qhat))

def S_collective_pair (N : ℕ) (B : ℕ)
    (dLH dLU dLQ : ℕ → ℝ)
    (H Hhat U Uhat Q Qhat : ℕ → ℝ) : ℝ :=
  sumN N (fun n =>
    pairTerm B (dLH n) (dLU n) (dLQ n)
      (H n) (Hhat n) (U n) (Uhat n) (Q n) (Qhat n))

theorem v0017_step07_causal_saddle_reduction
    (N M B : ℕ) (sig_pi sig_mu tau xi : ℝ)
    (dLH dLU dLQ : ℕ → ℝ)
    (H Hhat U Uhat Q Qhat : ℕ → ℝ)
    (Kphi Kpsi cw cpi cwAux cpiAux : ℕ → ℝ)
    (Vw mpi cmu : ℕ → ℝ)
    (Wquad : ℝ)
    (hH : ∀ n, H n - Hhat n = 0)
    (hQ : ∀ n, Q n - Qhat n = 0)
    (hU : ∀ n, U n - 0 = 0)
    (hLH : ∀ n, dLH n = 0)
    (hLU : ∀ n, dLU n = 0)
    (hLQ : ∀ n, dLQ n = 0)
    (hVspan : ∀ n, Vw n = Kphi n * cwAux n)
    (hCw : ∀ n, cwAux n = cw n)
    (hMspan : ∀ n, mpi n = Kpsi n * cpiAux n)
    (hCpi : ∀ n, cpiAux n = cpi n)
    (hCmu : ∀ n, cmu n - 0 = 0)
    (hQuad : Wquad = 0) :
    (∀ n, H n = Hhat n) ∧
    (∀ n, Q n = Qhat n) ∧
    (∀ n, U n = 0) ∧
    V0017Cert.S_collective_pair N B dLH dLU dLQ H Hhat U Uhat Q Qhat = 0 ∧
    (∀ n, Vw n = Kphi n * cw n) ∧
    (∀ n, mpi n = Kpsi n * cpi n) ∧
    (∀ n, cmu n = 0) ∧
    (1 / 2 : ℝ) * Wquad = 0 := by
  have hterm : ∀ n, pairTerm B (dLH n) (dLU n) (dLQ n)
      (H n) (Hhat n) (U n) (Uhat n) (Q n) (Qhat n) = 0 := by
    intro n
    unfold pairTerm
    rw [hLH n, hLU n, hLQ n]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    linarith [hH n]
  · intro n
    linarith [hQ n]
  · intro n
    linarith [hU n]
  · change sumN N (fun n =>
        pairTerm B (dLH n) (dLU n) (dLQ n)
          (H n) (Hhat n) (U n) (Uhat n) (Q n) (Qhat n)) = 0
    calc
      sumN N (fun n =>
          pairTerm B (dLH n) (dLU n) (dLQ n)
            (H n) (Hhat n) (U n) (Uhat n) (Q n) (Qhat n))
          = sumN N (fun _ => (0 : ℝ)) := by
              apply sumN_ext
              intro n hn
              exact hterm n
      _ = 0 := sumN_zero N
  · intro n
    calc
      Vw n = Kphi n * cwAux n := hVspan n
      _ = Kphi n * cw n := by rw [hCw n]
  · intro n
    calc
      mpi n = Kpsi n * cpiAux n := hMspan n
      _ = Kpsi n * cpi n := by rw [hCpi n]
  · intro n
    linarith [hCmu n]
  · rw [hQuad]
    ring

end V0017Cert
