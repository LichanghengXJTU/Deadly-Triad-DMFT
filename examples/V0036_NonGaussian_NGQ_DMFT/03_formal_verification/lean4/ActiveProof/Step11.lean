import DMFTFoundations

noncomputable section

namespace V0036Cert
open DMFTFoundations

private def fsum2 (f : ℕ → ℝ) : ℝ := f 0 + f 1

private def fsum3 (f : ℕ → ℝ) : ℝ := f 0 + f 1 + f 2

private def v0036Tmax3 (I : ℕ → ℝ) : ℝ := Real.log 3 / I 1

private def v0036cramer3Den (I : ℕ → ℝ) : ℝ :=
  Real.exp (-(v0036Tmax3 I) * I 0) +
    Real.exp (-(v0036Tmax3 I) * I 1) +
    Real.exp (-(v0036Tmax3 I) * I 2)

private def gramL (Kphi M1 Kpsi M2 : Mat) : ℝ :=
  fsum2 (fun i =>
    fsum3 (fun k =>
      (fsum2 (fun l => Kphi i l * M1 l k)) *
        (fsum3 (fun s => M2 i s * Kpsi k s))))

private def gramR (Kphi M1 Kpsi M2 : Mat) : ℝ :=
  fsum2 (fun i =>
    fsum3 (fun k =>
      (fsum3 (fun j =>
        (fsum2 (fun l => Kphi i l * M1 l j)) * Kpsi j k)) * M2 i k))

theorem v0036_ngq_step11_cramer_quenched_and_gram_isometry
    (I : ℕ → ℝ) (Kphi M1 Kpsi M2 : Mat) :
    (Real.exp (-(v0036Tmax3 I) * I 0) / v0036cramer3Den I +
        Real.exp (-(v0036Tmax3 I) * I 1) / v0036cramer3Den I +
        Real.exp (-(v0036Tmax3 I) * I 2) / v0036cramer3Den I = 1) ∧
      gramL Kphi M1 Kpsi M2 = gramR Kphi M1 Kpsi M2 := by
  constructor
  · have h0 : 0 < Real.exp (-(v0036Tmax3 I) * I 0) := Real.exp_pos _
    have h1 : 0 < Real.exp (-(v0036Tmax3 I) * I 1) := Real.exp_pos _
    have h2 : 0 < Real.exp (-(v0036Tmax3 I) * I 2) := Real.exp_pos _
    have hDpos :
        0 < Real.exp (-(v0036Tmax3 I) * I 0) +
          Real.exp (-(v0036Tmax3 I) * I 1) +
          Real.exp (-(v0036Tmax3 I) * I 2) := by
      linarith
    have hDne :
        Real.exp (-(v0036Tmax3 I) * I 0) +
          Real.exp (-(v0036Tmax3 I) * I 1) +
          Real.exp (-(v0036Tmax3 I) * I 2) ≠ 0 := ne_of_gt hDpos
    dsimp [v0036cramer3Den]
    calc
      Real.exp (-(v0036Tmax3 I) * I 0) /
            (Real.exp (-(v0036Tmax3 I) * I 0) +
              Real.exp (-(v0036Tmax3 I) * I 1) +
              Real.exp (-(v0036Tmax3 I) * I 2)) +
          Real.exp (-(v0036Tmax3 I) * I 1) /
            (Real.exp (-(v0036Tmax3 I) * I 0) +
              Real.exp (-(v0036Tmax3 I) * I 1) +
              Real.exp (-(v0036Tmax3 I) * I 2)) +
          Real.exp (-(v0036Tmax3 I) * I 2) /
            (Real.exp (-(v0036Tmax3 I) * I 0) +
              Real.exp (-(v0036Tmax3 I) * I 1) +
              Real.exp (-(v0036Tmax3 I) * I 2))
          = (Real.exp (-(v0036Tmax3 I) * I 0) +
                Real.exp (-(v0036Tmax3 I) * I 1)) /
              (Real.exp (-(v0036Tmax3 I) * I 0) +
                Real.exp (-(v0036Tmax3 I) * I 1) +
                Real.exp (-(v0036Tmax3 I) * I 2)) +
            Real.exp (-(v0036Tmax3 I) * I 2) /
              (Real.exp (-(v0036Tmax3 I) * I 0) +
                Real.exp (-(v0036Tmax3 I) * I 1) +
                Real.exp (-(v0036Tmax3 I) * I 2)) := by
        rw [← add_div]
      _ = (Real.exp (-(v0036Tmax3 I) * I 0) +
              Real.exp (-(v0036Tmax3 I) * I 1) +
              Real.exp (-(v0036Tmax3 I) * I 2)) /
            (Real.exp (-(v0036Tmax3 I) * I 0) +
              Real.exp (-(v0036Tmax3 I) * I 1) +
              Real.exp (-(v0036Tmax3 I) * I 2)) := by
        rw [← add_div]
      _ = 1 := by
        exact div_self hDne
  · dsimp [gramL, gramR, fsum2, fsum3]
    ring

end V0036Cert
