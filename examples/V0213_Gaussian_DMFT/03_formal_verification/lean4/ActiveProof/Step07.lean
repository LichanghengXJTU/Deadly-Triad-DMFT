import DMFTFoundations

namespace V0213Cert
open DMFTFoundations

theorem Step07_path_pair (A I : ℕ) (tA tI : ℕ → ℕ) (LU U : Mat)
    (hu : ∀ a i, tI i ≤ tA a → U a i = 0)
    (hl : ∀ a i, tA a < tI i → LU a i = 0) :
    sumN A (fun a => sumN I (fun i => LU a i * U a i)) = 0 := by
  apply Eq.trans _ (sumN_zero A)
  apply sumN_ext
  intro a _
  apply Eq.trans _ (sumN_zero I)
  apply sumN_ext
  intro i _
  rcases le_or_gt (tI i) (tA a) with h|h
  · rw [hu a i h, mul_zero]
  · rw [hl a i h, zero_mul]

theorem Step07_gram (D S_cnt s : ℕ) (Z : Mat) (c : Vec) (b r : ℝ) :
    b + r * sumN D (fun j => Z s j *
       (r * sumN S_cnt (fun u => Z u j * c u))) =
     b + sumN S_cnt (fun u => gram_from_Phi D (r * r) Z s u * c u) := by
  apply congrArg (fun x : ℝ => b + x)
  unfold gram_from_Phi
  rw [← sumN_scale_l]
  trans sumN D (fun j => sumN S_cnt (fun u => r * (Z s j * (r * (Z u j * c u)))))
  · apply sumN_ext
    intro j _
    rw [sumN_scale_l, sumN_scale_l, sumN_scale_l]
  rw [sumN_comm]
  apply sumN_ext
  intro u _
  rw [← sumN_scale_l, ← sumN_scale_r]
  apply sumN_ext
  intro j _
  ring

-- Step06 entrywise variations and response support. The support and pure-response hypotheses are explicit.
-- Time labels include all sectors. The projection uses accumulated coefficients, including each policy offset.
theorem v0213_step07_causal_saddle_reduction
    (A I : ℕ)
    (tA tI : ℕ → ℕ)
    (LU U : Mat)
    (Hpath Qpath LHpath LQpath : Mat)
    (N M S_cnt s : ℕ)
    (Phi Psi : Mat)
    (cW cPi cMu cEta : Vec)
    (bPi bMu B : ℝ)
    (hObs uObs dObs Caa Cba Cbb : ℝ)
    (h0 u0 q0 lh lu lq dh du dq dlh dlu dlq t : ℝ)
    (yD yTau cw cpi Fw Fpi Hdd Hdt Htt Qww Qpp Qwp LUwd LUwt LUpd LUpt : ℝ)
    (hu : ∀ a i, tI i ≤ tA a → U a i = 0)
    (hl : ∀ a i, tA a < tI i → LU a i = 0)
    (hh : ∀ i j, LHpath i j = 0)
    (hq : ∀ a b, LQpath a b = 0) :
    ((B * (lh * (h0+t*dh) / 2 + lu * (u0+t*du) + lq * (q0+t*dq) / 2)
     - B * (lh * hObs / 2 + lu * uObs + (q0+t*dq) * dObs / 2)
     - ((h0+t*dh) * Caa / 2 + (u0+t*du) * Cba + lq * Cbb / 2)) -
    (B * (lh * h0 / 2 + lu * u0 + lq * q0 / 2)
     - B * (lh * hObs / 2 + lu * uObs + q0 * dObs / 2)
     - (h0 * Caa / 2 + u0 * Cba + lq * Cbb / 2)) =
    t * (dh * (B * lh - Caa) / 2 + du * (B * lu - Cba) + dq * B * (lq - dObs) / 2)) ∧
    ((B * ((lh+t*dlh) * h0 / 2 + (lu+t*dlu) * u0 + (lq+t*dlq) * q0 / 2)
     - B * ((lh+t*dlh) * hObs / 2 + (lu+t*dlu) * uObs + q0 * dObs / 2)
     - (h0 * Caa / 2 + u0 * Cba + (lq+t*dlq) * Cbb / 2)) -
    (B * (lh * h0 / 2 + lu * u0 + lq * q0 / 2)
     - B * (lh * hObs / 2 + lu * uObs + q0 * dObs / 2)
     - (h0 * Caa / 2 + u0 * Cba + lq * Cbb / 2)) =
    t * (dlh * B * (h0 - hObs) / 2 + dlu * B * (u0 - uObs) + dlq * (B * q0 - Cbb) / 2)) ∧
    (sumN A (fun a => sumN I (fun i => LU a i * U a i)) = 0) ∧
    (B * (sumN I (fun i => sumN I (fun j => LHpath i j * Hpath i j)) / 2 +
      sumN A (fun a => sumN I (fun i => LU a i * U a i)) +
      sumN A (fun a => sumN A (fun b => LQpath a b * Qpath a b)) / 2) = 0) ∧
    (0 + (1 / Real.sqrt (N : ℝ)) * sumN N (fun j => Phi s j *
       ((1 / Real.sqrt (N : ℝ)) * sumN S_cnt (fun u => Phi u j * cW u))) =
     0 + sumN S_cnt (fun u => gram_from_Phi N ((1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ))) Phi s u * cW u)) ∧
    (bPi + (1 / Real.sqrt (M : ℝ)) * sumN M (fun j => Psi s j *
       ((1 / Real.sqrt (M : ℝ)) * sumN S_cnt (fun u => Psi u j * cPi u))) =
     bPi + sumN S_cnt (fun u => gram_from_Phi M ((1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ))) Psi s u * cPi u)) ∧
    (bMu + (1 / Real.sqrt (M : ℝ)) * sumN M (fun j => Psi s j *
       ((1 / Real.sqrt (M : ℝ)) * sumN S_cnt (fun u => Psi u j * cMu u))) =
     bMu + sumN S_cnt (fun u => gram_from_Phi M ((1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ))) Psi s u * cMu u)) ∧
    (1 + (1 / Real.sqrt (M : ℝ)) * sumN M (fun j => Psi s j *
       ((1 / Real.sqrt (M : ℝ)) * sumN S_cnt (fun u => Psi u j * cEta u))) =
     1 + sumN S_cnt (fun u => gram_from_Phi M ((1 / Real.sqrt (M : ℝ)) * (1 / Real.sqrt (M : ℝ))) Psi s u * cEta u)) ∧
    (S_collective_pair B (zero_U_OP Hdd Hdt Htt Qww Qpp 0 Qwp 0 0)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt 0 0) = 0) ∧
    (S_traj_single_exponent cw cpi 0 yD yTau Fw Fpi 0
      (zero_U_OP Hdd Hdt Htt Qww Qpp 0 Qwp 0 0)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt 0 0) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * yTau * Hdt + yTau ^ 2 * Htt)) := by
  have hp := Step07_path_pair A I tA tI LU U hu hl
  constructor
  · ring
  constructor
  · ring
  constructor
  · exact hp
  constructor
  · rw [hp]
    simp only [hh, hq, zero_mul, sumN_zero]
    ring
  constructor
  · apply Step07_gram
  constructor
  · apply Step07_gram
  constructor
  · apply Step07_gram
  constructor
  · apply Step07_gram
  constructor
  · dsimp only [S_collective_pair, zero_U_OP, zero_LQ_LH_Conj]
    ring
  · dsimp only [S_traj_single_exponent, zero_U_OP, zero_LQ_LH_Conj]
    ring

end V0213Cert
