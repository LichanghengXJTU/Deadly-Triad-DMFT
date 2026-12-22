import DMFTFoundations

noncomputable section

namespace V0002Cert

open DMFTFoundations

def step07_gateaux_rhs (B_r : ℝ) (N M : ℕ) (h F : Vec) (H U Q : Mat)
    (dLH dLU dLQ : Mat) : ℝ :=
  (B_r / 2) * sumN N (fun u => sumN N (fun v => dLH u v * (H u v - h u * h v))) +
  B_r * sumN M (fun a => sumN N (fun u => dLU a u * (U a u - h u * F a))) +
  (B_r / 2) * sumN M (fun a => sumN M (fun a' => dLQ a a' * (Q a a' - F a * F a')))

def step07_gateaux_expanded (B_r : ℝ) (N M : ℕ) (h F : Vec) (H U Q : Mat)
    (dLH dLU dLQ : Mat) : ℝ :=
  (B_r / 2) * sumN N (fun u => sumN N (fun v => dLH u v * H u v)) -
  (B_r / 2) * sumN N (fun u => sumN N (fun v => dLH u v * (h u * h v))) +
  B_r * sumN M (fun a => sumN N (fun u => dLU a u * U a u)) -
  B_r * sumN M (fun a => sumN N (fun u => dLU a u * (h u * F a))) +
  (B_r / 2) * sumN M (fun a => sumN M (fun a' => dLQ a a' * Q a a')) -
  (B_r / 2) * sumN M (fun a => sumN M (fun a' => dLQ a a' * (F a * F a')))

def step07_matVec (rows cols : ℕ) (A : Mat) (v : Vec) : Vec :=
  fun i => dot cols (A i) v

def step07_transposeVec (S N : ℕ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => dot S (fun s => Phi s j) c

def step07_kernelVec (S N : ℕ) (inv_sN : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_sN * step07_transposeVec S N Phi c j

def step07_kernel_span_V (S N : ℕ) (inv_sN : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun s => inv_sN * step07_matVec S N Phi (step07_kernelVec S N inv_sN Phi c) s

theorem v0002_step07_causal_saddle_reduction
    (N M S B : ℕ)
    (inv_N inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (hInv : inv_sN * inv_sN = inv_N)
    (h F : Vec)
    (H U Q dLH dLU dLQ : Mat)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (Phi : Mat) (c : Vec)
    (KB : KernelBlocks) (w_R : Vec) (X Xhat : Param3) :
    step07_gateaux_rhs (B : ℝ) N M h F H U Q dLH dLU dLQ =
      step07_gateaux_expanded (B : ℝ) N M h F H U Q dLH dLU dLQ ∧
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
        -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair (B : ℝ)
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    (∀ s : ℕ, step07_kernel_span_V S N inv_sN Phi c s =
      step07_matVec S S (gram_from_Phi N inv_N Phi) c s) := by
  have hEq := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB (B : ℝ) inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  constructor
  · dsimp only [step07_gateaux_rhs, step07_gateaux_expanded]
    have hHinner : ∀ u,
        sumN N (fun v => dLH u v * (H u v - h u * h v)) =
          sumN N (fun v => dLH u v * H u v) -
            sumN N (fun v => dLH u v * (h u * h v)) := by
      intro u
      rw [← sumN_minus N (fun v => dLH u v * H u v)
        (fun v => dLH u v * (h u * h v))]
      apply sumN_ext
      intro v _
      ring
    have hH :
        sumN N (fun u => sumN N (fun v => dLH u v * (H u v - h u * h v))) =
          sumN N (fun u => sumN N (fun v => dLH u v * H u v)) -
            sumN N (fun u => sumN N (fun v => dLH u v * (h u * h v))) := by
      rw [sumN_ext N
        (fun u => sumN N (fun v => dLH u v * (H u v - h u * h v)))
        (fun u => sumN N (fun v => dLH u v * H u v) -
          sumN N (fun v => dLH u v * (h u * h v)))
        (fun u _ => hHinner u)]
      exact sumN_minus N
        (fun u => sumN N (fun v => dLH u v * H u v))
        (fun u => sumN N (fun v => dLH u v * (h u * h v)))
    have hUinner : ∀ a,
        sumN N (fun u => dLU a u * (U a u - h u * F a)) =
          sumN N (fun u => dLU a u * U a u) -
            sumN N (fun u => dLU a u * (h u * F a)) := by
      intro a
      rw [← sumN_minus N (fun u => dLU a u * U a u)
        (fun u => dLU a u * (h u * F a))]
      apply sumN_ext
      intro u _
      ring
    have hU :
        sumN M (fun a => sumN N (fun u => dLU a u * (U a u - h u * F a))) =
          sumN M (fun a => sumN N (fun u => dLU a u * U a u)) -
            sumN M (fun a => sumN N (fun u => dLU a u * (h u * F a))) := by
      rw [sumN_ext M
        (fun a => sumN N (fun u => dLU a u * (U a u - h u * F a)))
        (fun a => sumN N (fun u => dLU a u * U a u) -
          sumN N (fun u => dLU a u * (h u * F a)))
        (fun a _ => hUinner a)]
      exact sumN_minus M
        (fun a => sumN N (fun u => dLU a u * U a u))
        (fun a => sumN N (fun u => dLU a u * (h u * F a)))
    have hQinner : ∀ a,
        sumN M (fun a' => dLQ a a' * (Q a a' - F a * F a')) =
          sumN M (fun a' => dLQ a a' * Q a a') -
            sumN M (fun a' => dLQ a a' * (F a * F a')) := by
      intro a
      rw [← sumN_minus M (fun a' => dLQ a a' * Q a a')
        (fun a' => dLQ a a' * (F a * F a'))]
      apply sumN_ext
      intro a' _
      ring
    have hQ :
        sumN M (fun a => sumN M (fun a' => dLQ a a' * (Q a a' - F a * F a'))) =
          sumN M (fun a => sumN M (fun a' => dLQ a a' * Q a a')) -
            sumN M (fun a => sumN M (fun a' => dLQ a a' * (F a * F a'))) := by
      rw [sumN_ext M
        (fun a => sumN M (fun a' => dLQ a a' * (Q a a' - F a * F a')))
        (fun a => sumN M (fun a' => dLQ a a' * Q a a') -
          sumN M (fun a' => dLQ a a' * (F a * F a')))
        (fun a _ => hQinner a)]
      exact sumN_minus M
        (fun a => sumN M (fun a' => dLQ a a' * Q a a'))
        (fun a => sumN M (fun a' => dLQ a a' * (F a * F a')))
    rw [hH, hU, hQ]
    ring
  · constructor
    · exact hEq.1
    · constructor
      · exact hEq.2.1
      · intro s
        dsimp only [step07_kernel_span_V, step07_matVec, step07_kernelVec,
          step07_transposeVec, gram_from_Phi, dot]
        have h1 :
            sumN N (fun j => Phi s j *
              (inv_sN * sumN S (fun t => Phi t j * c t))) =
              inv_sN * sumN N (fun j => Phi s j *
                sumN S (fun t => Phi t j * c t)) := by
          rw [← sumN_scale_l N inv_sN
            (fun j => Phi s j * sumN S (fun t => Phi t j * c t))]
          apply sumN_ext
          intro j _
          ring
        have h2 :
            sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t)) =
              sumN N (fun j =>
                sumN S (fun t => Phi s j * (Phi t j * c t))) := by
          apply sumN_ext
          intro j _
          exact (sumN_scale_l S (Phi s j)
            (fun t => Phi t j * c t)).symm
        have h4 : ∀ t,
            sumN N (fun j => Phi s j * (Phi t j * c t)) =
              sumN N (fun j => Phi s j * Phi t j) * c t := by
          intro t
          rw [← sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)]
          apply sumN_ext
          intro j _
          ring
        have h5 :
            sumN N (fun j =>
              sumN S (fun t => Phi s j * (Phi t j * c t))) =
              sumN S (fun t =>
                sumN N (fun j => Phi s j * Phi t j) * c t) := by
          rw [sumN_comm N S
            (fun j t => Phi s j * (Phi t j * c t))]
          apply sumN_ext
          intro t _
          exact h4 t
        have hX :
            sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t)) =
              sumN S (fun t =>
                sumN N (fun j => Phi s j * Phi t j) * c t) := h2.trans h5
        have hR :
            inv_N * sumN S (fun t =>
              sumN N (fun j => Phi s j * Phi t j) * c t) =
              sumN S (fun t =>
                (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c t) := by
          rw [← sumN_scale_l S inv_N
            (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)]
          apply sumN_ext
          intro t _
          ring
        calc
          inv_sN * sumN N (fun j => Phi s j *
              (inv_sN * sumN S (fun t => Phi t j * c t)))
              = inv_sN * (inv_sN * sumN N (fun j => Phi s j *
                  sumN S (fun t => Phi t j * c t))) := by rw [h1]
          _ = (inv_sN * inv_sN) * sumN N (fun j => Phi s j *
                sumN S (fun t => Phi t j * c t)) := by ring
          _ = inv_N * sumN N (fun j => Phi s j *
                sumN S (fun t => Phi t j * c t)) := by rw [hInv]
          _ = inv_N * sumN S (fun t =>
                sumN N (fun j => Phi s j * Phi t j) * c t) := by rw [hX]
          _ = sumN S (fun t =>
                (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c t) := hR

end V0002Cert
