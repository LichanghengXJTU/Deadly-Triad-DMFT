import DMFTFoundations

noncomputable section

namespace V0074Cert

open DMFTFoundations

theorem v0074_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (ccw : Vec) (inv_N sN : ℝ)
    (hsq : sN * sN = inv_N) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
       -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) ∧
    (S_collective_pair B_r OP0 L0 = 0) ∧
    (∀ s, sN * sumN N (fun j => Phi s j *
        (sN * sumN S (fun t => Phi t j * ccw t))) =
       dot S (fun t => gram_from_Phi N inv_N Phi s t) ccw) := by
  dsimp only
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  refine ⟨h16.1, h16.2.1, ?_⟩
  intro s
  unfold dot gram_from_Phi
  dsimp only
  have h1 : sumN N (fun j => Phi s j * (sN * sumN S (fun t => Phi t j * ccw t)))
      = sumN N (fun j => sN * (Phi s j * sumN S (fun t => Phi t j * ccw t))) := by
    apply sumN_ext
    intro j hj
    ring
  have h2 : sumN N (fun j => sN * (Phi s j * sumN S (fun t => Phi t j * ccw t)))
      = sN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * ccw t)) :=
    sumN_scale_l N sN (fun j => Phi s j * sumN S (fun t => Phi t j * ccw t))
  have h3 : sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * ccw t))
      = sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * ccw t))) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_l S (Phi s j) (fun t => Phi t j * ccw t)).symm
  have h4 : sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * ccw t)))
      = sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * ccw t))) :=
    sumN_comm N S (fun j t => Phi s j * (Phi t j * ccw t))
  calc
    sN * sumN N (fun j => Phi s j * (sN * sumN S (fun t => Phi t j * ccw t)))
        = sN * sumN N (fun j => sN * (Phi s j * sumN S (fun t => Phi t j * ccw t))) := by
            rw [h1]
    _ = sN * (sN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * ccw t))) := by
            rw [h2]
    _ = (sN * sN) * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * ccw t)) := by
            ring
    _ = inv_N * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * ccw t)) := by
            rw [hsq]
    _ = inv_N * sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * ccw t))) := by
            rw [h3]
    _ = inv_N * sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * ccw t))) := by
            rw [h4]
    _ = sumN S (fun t => inv_N * sumN N (fun j => Phi s j * (Phi t j * ccw t))) :=
            (sumN_scale_l S inv_N (fun t => sumN N (fun j => Phi s j * (Phi t j * ccw t)))).symm
    _ = sumN S (fun t => (inv_N * sumN N (fun j => Phi s j * Phi t j)) * ccw t) := by
            apply sumN_ext
            intro t ht
            have ht1 : sumN N (fun j => Phi s j * (Phi t j * ccw t))
                = sumN N (fun j => (Phi s j * Phi t j) * ccw t) := by
              apply sumN_ext
              intro j hj
              ring
            rw [ht1]
            rw [sumN_scale_r N (ccw t) (fun j => Phi s j * Phi t j)]
            ring

end V0074Cert
