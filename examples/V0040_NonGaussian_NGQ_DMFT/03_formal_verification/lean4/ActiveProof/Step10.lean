import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

def step10_covAround (B : ℕ) (w : ℕ → ℝ)
    (x y : ℕ → Vec) (mx my : Vec) : Mat :=
  fun i j => sumN B (fun b => w b * ((x b i - mx i) * (y b j - my j)))

theorem v0040_ngq_step10_frechet_covariance_evolution
    (B i j : ℕ) (w : ℕ → ℝ)
    (z dz : ℕ → Vec) (mz mdz : Vec) :
    step10_covAround B w
      (fun b k => z b k + dz b k)
      (fun b k => z b k + dz b k)
      (fun k => mz k + mdz k)
      (fun k => mz k + mdz k) i j
    =
    step10_covAround B w z z mz mz i j
    + step10_covAround B w z dz mz mdz i j
    + step10_covAround B w dz z mdz mz i j
    + step10_covAround B w dz dz mdz mdz i j := by
  dsimp only [step10_covAround]
  have h : ∀ b : ℕ,
      w b * (((z b i + dz b i) - (mz i + mdz i)) *
        ((z b j + dz b j) - (mz j + mdz j)))
      = w b * ((z b i - mz i) * (z b j - mz j))
        + w b * ((z b i - mz i) * (dz b j - mdz j))
        + w b * ((dz b i - mdz i) * (z b j - mz j))
        + w b * ((dz b i - mdz i) * (dz b j - mdz j)) := by
    intro b
    ring
  calc
    sumN B (fun b => w b * (((z b i + dz b i) - (mz i + mdz i)) *
        ((z b j + dz b j) - (mz j + mdz j))))
      = sumN B (fun b =>
          w b * ((z b i - mz i) * (z b j - mz j))
          + w b * ((z b i - mz i) * (dz b j - mdz j))
          + w b * ((dz b i - mdz i) * (z b j - mz j))
          + w b * ((dz b i - mdz i) * (dz b j - mdz j))) := by
        apply sumN_ext
        intro b hb
        exact h b
    _ = sumN B (fun b => w b * ((z b i - mz i) * (z b j - mz j)))
        + sumN B (fun b => w b * ((z b i - mz i) * (dz b j - mdz j)))
        + sumN B (fun b => w b * ((dz b i - mdz i) * (z b j - mz j)))
        + sumN B (fun b => w b * ((dz b i - mdz i) * (dz b j - mdz j))) := by
        rw [sumN_plus, sumN_plus, sumN_plus]

end V0040Cert
