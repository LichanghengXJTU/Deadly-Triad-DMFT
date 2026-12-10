import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

private lemma step10_sumN_four (n : ℕ) (f1 f2 f3 f4 : ℕ → ℝ) :
    sumN n (fun i => f1 i + f2 i + f3 i + f4 i) =
      (sumN n f1 + sumN n f2) + (sumN n f3 + sumN n f4) := by
  calc
    sumN n (fun i => f1 i + f2 i + f3 i + f4 i)
        = sumN n (fun i => (f1 i + f2 i) + (f3 i + f4 i)) := by
            apply sumN_ext
            intro i hi
            ring
    _ = sumN n (fun i => f1 i + f2 i) + sumN n (fun i => f3 i + f4 i) := by
            rw [sumN_plus]
    _ = (sumN n f1 + sumN n f2) + (sumN n f3 + sumN n f4) := by
            rw [sumN_plus (n := n) (f := f1) (g := f2)]
            rw [sumN_plus (n := n) (f := f3) (g := f4)]

theorem v0036_ngq_step10_frechet_covariance_evolution
    (B : ℕ) (wt : ℕ → ℝ) (z dz : ℕ → Vec) (i j : ℕ) :
    sumN B
      (fun b =>
        wt b *
          (((z b i + dz b i) -
              sumN B (fun c => wt c * (z c i + dz c i))) *
            ((z b j + dz b j) -
              sumN B (fun c => wt c * (z c j + dz c j))))) =
    sumN B
      (fun b =>
        wt b *
          ((z b i - sumN B (fun c => wt c * z c i)) *
            (z b j - sumN B (fun c => wt c * z c j)))) +
    sumN B
      (fun b =>
        wt b *
          ((z b i - sumN B (fun c => wt c * z c i)) *
            (dz b j - sumN B (fun c => wt c * dz c j)))) +
    sumN B
      (fun b =>
        wt b *
          ((z b j - sumN B (fun c => wt c * z c j)) *
            (dz b i - sumN B (fun c => wt c * dz c i)))) +
    sumN B
      (fun b =>
        wt b *
          ((dz b i - sumN B (fun c => wt c * dz c i)) *
            (dz b j - sumN B (fun c => wt c * dz c j)))) := by
  let zbi : ℝ := sumN B (fun c => wt c * z c i)
  let zbj : ℝ := sumN B (fun c => wt c * z c j)
  let dbi : ℝ := sumN B (fun c => wt c * dz c i)
  let dbj : ℝ := sumN B (fun c => wt c * dz c j)
  have hnext_i :
      sumN B (fun c => wt c * (z c i + dz c i)) = zbi + dbi := by
    calc
      sumN B (fun c => wt c * (z c i + dz c i))
          = sumN B (fun c => wt c * z c i + wt c * dz c i) := by
              apply sumN_ext
              intro c hc
              ring
      _ = sumN B (fun c => wt c * z c i) + sumN B (fun c => wt c * dz c i) := by
              rw [sumN_plus]
      _ = zbi + dbi := by
              rfl
  have hnext_j :
      sumN B (fun c => wt c * (z c j + dz c j)) = zbj + dbj := by
    calc
      sumN B (fun c => wt c * (z c j + dz c j))
          = sumN B (fun c => wt c * z c j + wt c * dz c j) := by
              apply sumN_ext
              intro c hc
              ring
      _ = sumN B (fun c => wt c * z c j) + sumN B (fun c => wt c * dz c j) := by
              rw [sumN_plus]
      _ = zbj + dbj := by
              rfl
  rw [hnext_i, hnext_j]
  have hExp :
      sumN B
        (fun b =>
          wt b *
            (((z b i + dz b i) - (zbi + dbi)) *
              ((z b j + dz b j) - (zbj + dbj)))) =
      sumN B
        (fun b =>
          wt b *
            ((z b i - zbi) * (z b j - zbj) +
              (z b i - zbi) * (dz b j - dbj) +
              (z b j - zbj) * (dz b i - dbi) +
              (dz b i - dbi) * (dz b j - dbj))) := by
    apply sumN_ext
    intro b hb
    ring
  have hSplit :
      sumN B
        (fun b =>
          wt b *
            ((z b i - zbi) * (z b j - zbj) +
              (z b i - zbi) * (dz b j - dbj) +
              (z b j - zbj) * (dz b i - dbi) +
              (dz b i - dbi) * (dz b j - dbj))) =
      sumN B (fun b => wt b * ((z b i - zbi) * (z b j - zbj))) +
      sumN B (fun b => wt b * ((z b i - zbi) * (dz b j - dbj))) +
      sumN B (fun b => wt b * ((z b j - zbj) * (dz b i - dbi))) +
      sumN B (fun b => wt b * ((dz b i - dbi) * (dz b j - dbj))) := by
    calc
      sumN B
          (fun b =>
            wt b *
              ((z b i - zbi) * (z b j - zbj) +
                (z b i - zbi) * (dz b j - dbj) +
                (z b j - zbj) * (dz b i - dbi) +
                (dz b i - dbi) * (dz b j - dbj)))
          = sumN B
              (fun b =>
                wt b * ((z b i - zbi) * (z b j - zbj)) +
                wt b * ((z b i - zbi) * (dz b j - dbj)) +
                wt b * ((z b j - zbj) * (dz b i - dbi)) +
                wt b * ((dz b i - dbi) * (dz b j - dbj))) := by
              apply sumN_ext
              intro b hb
              ring
      _ = (sumN B (fun b => wt b * ((z b i - zbi) * (z b j - zbj))) +
            sumN B (fun b => wt b * ((z b i - zbi) * (dz b j - dbj)))) +
          (sumN B (fun b => wt b * ((z b j - zbj) * (dz b i - dbi))) +
            sumN B (fun b => wt b * ((dz b i - dbi) * (dz b j - dbj)))) := by
              rw [step10_sumN_four]
      _ = sumN B (fun b => wt b * ((z b i - zbi) * (z b j - zbj))) +
            sumN B (fun b => wt b * ((z b i - zbi) * (dz b j - dbj))) +
            sumN B (fun b => wt b * ((z b j - zbj) * (dz b i - dbi))) +
            sumN B (fun b => wt b * ((dz b i - dbi) * (dz b j - dbj))) := by
              ring
  have hmain :
      sumN B
        (fun b =>
          wt b *
            (((z b i + dz b i) - (zbi + dbi)) *
              ((z b j + dz b j) - (zbj + dbj)))) =
      sumN B (fun b => wt b * ((z b i - zbi) * (z b j - zbj))) +
      sumN B (fun b => wt b * ((z b i - zbi) * (dz b j - dbj))) +
      sumN B (fun b => wt b * ((z b j - zbj) * (dz b i - dbi))) +
      sumN B (fun b => wt b * ((dz b i - dbi) * (dz b j - dbj))) := by
    calc
      sumN B
          (fun b =>
            wt b *
              (((z b i + dz b i) - (zbi + dbi)) *
                ((z b j + dz b j) - (zbj + dbj))))
          = sumN B
              (fun b =>
                wt b *
                  ((z b i - zbi) * (z b j - zbj) +
                    (z b i - zbi) * (dz b j - dbj) +
                    (z b j - zbj) * (dz b i - dbi) +
                    (dz b i - dbi) * (dz b j - dbj))) := hExp
      _ = sumN B (fun b => wt b * ((z b i - zbi) * (z b j - zbj))) +
            sumN B (fun b => wt b * ((z b i - zbi) * (dz b j - dbj))) +
            sumN B (fun b => wt b * ((z b j - zbj) * (dz b i - dbi))) +
            sumN B (fun b => wt b * ((dz b i - dbi) * (dz b j - dbj))) := hSplit
  dsimp only [zbi, zbj, dbi, dbj] at hmain ⊢
  exact hmain

end V0036Cert

end
