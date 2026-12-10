import DMFTFoundations

noncomputable section

namespace V0005Cert

open DMFTFoundations

def S_collective_pair_N (N : ℕ) (LU U : Vec) : ℝ :=
  - sumN N (fun n => LU n * U n)

def Kphi11 (a p11 p12 p21 p22 : ℝ) : ℝ :=
  a * (p11 ^ 2 + p12 ^ 2)

def Kphi12 (a p11 p12 p21 p22 : ℝ) : ℝ :=
  a * (p11 * p21 + p12 * p22)

def Kphi21 (a p11 p12 p21 p22 : ℝ) : ℝ :=
  a * (p21 * p11 + p22 * p12)

def Kphi22 (a p11 p12 p21 p22 : ℝ) : ℝ :=
  a * (p21 ^ 2 + p22 ^ 2)

def Vw1 (a p11 p12 p21 p22 cw1 cw2 : ℝ) : ℝ :=
  a * (p11 * (p11 * cw1 + p21 * cw2) + p12 * (p12 * cw1 + p22 * cw2))

def Vw2 (a p11 p12 p21 p22 cw1 cw2 : ℝ) : ℝ :=
  a * (p21 * (p11 * cw1 + p21 * cw2) + p22 * (p12 * cw1 + p22 * cw2))

def Kpsi11 (b q11 q12 q21 q22 : ℝ) : ℝ :=
  b * (q11 ^ 2 + q12 ^ 2)

def Kpsi12 (b q11 q12 q21 q22 : ℝ) : ℝ :=
  b * (q11 * q21 + q12 * q22)

def Kpsi21 (b q11 q12 q21 q22 : ℝ) : ℝ :=
  b * (q21 * q11 + q22 * q12)

def Kpsi22 (b q11 q12 q21 q22 : ℝ) : ℝ :=
  b * (q21 ^ 2 + q22 ^ 2)

def mPi1 (b q11 q12 q21 q22 cpi1 cpi2 : ℝ) : ℝ :=
  b * (q11 * (q11 * cpi1 + q21 * cpi2) + q12 * (q12 * cpi1 + q22 * cpi2))

def mPi2 (b q11 q12 q21 q22 cpi1 cpi2 : ℝ) : ℝ :=
  b * (q21 * (q11 * cpi1 + q21 * cpi2) + q22 * (q12 * cpi1 + q22 * cpi2))

theorem v0005_step07_causal_saddle_reduction
    (N : ℕ) (LH LQ LU U : Vec)
    (alpha beta : ℝ)
    (p11 p12 p21 p22 q11 q12 q21 q22 : ℝ)
    (cw1 cw2 cpi1 cpi2 cmu theta_next theta : ℝ)
    (hH : ∀ n, 2 * LH n = 0)
    (hQ : ∀ n, 2 * LQ n = 0)
    (hU : ∀ n, 2 * U n = 0)
    (hLU : ∀ n, LU n = 0)
    (hcmu : cmu = 0)
    (htheta : theta_next = theta) :
    (∀ n, LH n = 0) ∧
    (∀ n, LQ n = 0) ∧
    (∀ n, U n = 0) ∧
    S_collective_pair_N N LU U = 0 ∧
    Vw1 alpha p11 p12 p21 p22 cw1 cw2 =
      Kphi11 alpha p11 p12 p21 p22 * cw1 +
      Kphi12 alpha p11 p12 p21 p22 * cw2 ∧
    Vw2 alpha p11 p12 p21 p22 cw1 cw2 =
      Kphi21 alpha p11 p12 p21 p22 * cw1 +
      Kphi22 alpha p11 p12 p21 p22 * cw2 ∧
    mPi1 beta q11 q12 q21 q22 cpi1 cpi2 =
      Kpsi11 beta q11 q12 q21 q22 * cpi1 +
      Kpsi12 beta q11 q12 q21 q22 * cpi2 ∧
    mPi2 beta q11 q12 q21 q22 cpi1 cpi2 =
      Kpsi21 beta q11 q12 q21 q22 * cpi1 +
      Kpsi22 beta q11 q12 q21 q22 * cpi2 ∧
    cmu = 0 ∧
    theta_next + cmu = theta := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    linarith [hH n]
  · intro n
    linarith [hQ n]
  · intro n
    linarith [hU n]
  · unfold S_collective_pair_N
    have hsum : sumN N (fun n => LU n * U n) = 0 := by
      have hzero : sumN N (fun n => LU n * U n) = sumN N (fun _ => (0 : ℝ)) := by
        apply sumN_ext
        intro i hi
        change LU i * U i = 0
        rw [hLU i]
        ring
      rw [hzero]
      exact sumN_zero N
    rw [hsum]
    ring
  · unfold Vw1 Kphi11 Kphi12
    ring
  · unfold Vw2 Kphi21 Kphi22
    ring
  · unfold mPi1 Kpsi11 Kpsi12
    ring
  · unfold mPi2 Kpsi21 Kpsi22
    ring
  · exact hcmu
  · rw [htheta, hcmu]
    ring

end V0005Cert

end
