import DMFTFoundations

noncomputable section

namespace V0046Cert

open DMFTFoundations

theorem v0046_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (inv_N : ℝ) (c : Vec)
    (hN : inv_N = inv_sN * inv_sN) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (∀ s, s < S →
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t)))
        = sumN S (fun t => gram_from_Phi N inv_N Phi s t * c t)) ∧
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r OP0 L0 = 0 := by
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro s _
    have hpoint : ∀ j, Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t))
        = inv_sN * sumN S (fun t => Phi s j * (Phi t j * c t)) := by
      intro j
      rw [sumN_scale_l S (Phi s j) (fun t => Phi t j * c t)]
      ring
    have hsum1 :
        sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t)))
          = sumN N (fun j => inv_sN * sumN S (fun t => Phi s j * (Phi t j * c t))) := by
      apply sumN_ext
      intro j _
      exact hpoint j
    have hinner_t : ∀ t, sumN N (fun j => Phi s j * (Phi t j * c t))
        = (sumN N (fun j => Phi s j * Phi t j)) * c t := by
      intro t
      calc
        sumN N (fun j => Phi s j * (Phi t j * c t))
            = sumN N (fun j => (Phi s j * Phi t j) * c t) := by
              apply sumN_ext
              intro j _
              ring
        _ = (sumN N (fun j => Phi s j * Phi t j)) * c t := by
              rw [sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)]
    have hsum2 :
        sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))
          = sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
      apply sumN_ext
      intro t _
      exact hinner_t t
    have hgram :
        sumN S (fun t => gram_from_Phi N inv_N Phi s t * c t)
          = inv_N * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
      unfold gram_from_Phi
      calc
        sumN S (fun t => (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c t)
            = sumN S (fun t => inv_N * ((sumN N (fun j => Phi s j * Phi t j)) * c t)) := by
              apply sumN_ext
              intro t _
              ring
        _ = inv_N * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
              rw [sumN_scale_l S inv_N (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)]
    calc
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t)))
          = inv_sN * sumN N (fun j => inv_sN * sumN S (fun t => Phi s j * (Phi t j * c t))) := by
              rw [hsum1]
      _ = inv_sN * (inv_sN * sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t)))) := by
              rw [sumN_scale_l N inv_sN (fun j => sumN S (fun t => Phi s j * (Phi t j * c t)))]
      _ = inv_sN * (inv_sN * sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))) := by
              rw [sumN_comm N S (fun j t => Phi s j * (Phi t j * c t))]
      _ = inv_sN * (inv_sN * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)) := by
              rw [hsum2]
      _ = sumN S (fun t => gram_from_Phi N inv_N Phi s t * c t) := by
              rw [hgram, hN]
              ring
  · exact h16.1
  · exact h16.2.1

end V0046Cert
