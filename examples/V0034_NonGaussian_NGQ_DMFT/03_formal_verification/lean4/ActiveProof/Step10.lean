import DMFTFoundations

noncomputable section

namespace V0034Cert

open DMFTFoundations

private def step10_mz (p : ℝ) (z1 z2 : Vec) (i : ℕ) : ℝ :=
  p * z1 i + (1 - p) * z2 i

private def step10_md (p : ℝ) (dz1 dz2 : Vec) (i : ℕ) : ℝ :=
  p * dz1 i + (1 - p) * dz2 i

theorem v0034_ngq_step10_frechet_covariance_evolution
    (p : ℝ) (z1 z2 dz1 dz2 : Vec) (i j : ℕ) :
    p * ((z1 i + dz1 i) - (step10_mz p z1 z2 i + step10_md p dz1 dz2 i)) *
        ((z1 j + dz1 j) - (step10_mz p z1 z2 j + step10_md p dz1 dz2 j)) +
      (1 - p) * ((z2 i + dz2 i) - (step10_mz p z1 z2 i + step10_md p dz1 dz2 i)) *
        ((z2 j + dz2 j) - (step10_mz p z1 z2 j + step10_md p dz1 dz2 j))
    =
    (p * (z1 i - step10_mz p z1 z2 i) * (z1 j - step10_mz p z1 z2 j) +
      (1 - p) * (z2 i - step10_mz p z1 z2 i) * (z2 j - step10_mz p z1 z2 j)) +
    (p * (z1 i - step10_mz p z1 z2 i) * (dz1 j - step10_md p dz1 dz2 j) +
      (1 - p) * (z2 i - step10_mz p z1 z2 i) * (dz2 j - step10_md p dz1 dz2 j)) +
    (p * (dz1 i - step10_md p dz1 dz2 i) * (z1 j - step10_mz p z1 z2 j) +
      (1 - p) * (dz2 i - step10_md p dz1 dz2 i) * (z2 j - step10_mz p z1 z2 j)) +
    (p * (dz1 i - step10_md p dz1 dz2 i) * (dz1 j - step10_md p dz1 dz2 j) +
      (1 - p) * (dz2 i - step10_md p dz1 dz2 i) * (dz2 j - step10_md p dz1 dz2 j))
  := by
  unfold step10_mz step10_md
  ring

end V0034Cert
