import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

theorem v0032_ngq_step10_frechet_covariance_evolution
    (B : ℕ) (w : ℕ → ℝ) (z dz : ℕ → Vec) (zbar dzbar : Vec) :
    (fun i j : ℕ =>
      sumN B (fun b =>
        w b * (((z b i + dz b i) - (zbar i + dzbar i)) *
          ((z b j + dz b j) - (zbar j + dzbar j)))))
    = (fun i j : ℕ =>
      sumN B (fun b => w b * ((z b i - zbar i) * (z b j - zbar j)))
      + sumN B (fun b => w b * ((z b i - zbar i) * (dz b j - dzbar j)))
      + sumN B (fun b => w b * ((dz b i - dzbar i) * (z b j - zbar j)))
      + sumN B (fun b => w b * ((dz b i - dzbar i) * (dz b j - dzbar j)))) := by
  funext i j
  calc
    sumN B (fun b =>
        w b * (((z b i + dz b i) - (zbar i + dzbar i)) *
          ((z b j + dz b j) - (zbar j + dzbar j))))
        = sumN B (fun b =>
            (w b * ((z b i - zbar i) * (z b j - zbar j))
              + w b * ((z b i - zbar i) * (dz b j - dzbar j)))
            + (w b * ((dz b i - dzbar i) * (z b j - zbar j))
              + w b * ((dz b i - dzbar i) * (dz b j - dzbar j)))) := by
          apply sumN_ext
          intro b hb
          ring
    _ = sumN B (fun b => w b * ((z b i - zbar i) * (z b j - zbar j)))
          + sumN B (fun b => w b * ((z b i - zbar i) * (dz b j - dzbar j)))
          + sumN B (fun b => w b * ((dz b i - dzbar i) * (z b j - zbar j)))
          + sumN B (fun b => w b * ((dz b i - dzbar i) * (dz b j - dzbar j))) := by
          simp only [sumN_plus]
          ring

end V0032Cert
