import DMFTFoundations

noncomputable section

namespace V0185Cert

open DMFTFoundations

theorem v0185_step07_causal_saddle_reduction
    (N M S : ℕ)
    (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_w : Vec) (inv_N : ℝ)
    (hN : inv_sN * inv_sN = inv_N) :
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    (∀ s, inv_sN * sumN N
        (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c_w t))) =
      sumN S (fun t => gram_from_Phi N inv_N Phi s t * c_w t)) := by
  have h16 :=
    eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
      yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  refine ⟨h16.1, h16.2.1, ?_⟩
  intro s
  have h1 :
      sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c_w t)))
        = inv_sN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_w t)) := by
    calc
      sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c_w t)))
          = sumN N (fun j => inv_sN * (Phi s j * sumN S (fun t => Phi t j * c_w t))) := by
              apply sumN_ext
              intro j hj
              ring
      _ = inv_sN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_w t)) := by
              rw [sumN_scale_l N inv_sN (fun j => Phi s j * sumN S (fun t => Phi t j * c_w t))]
  have h3 :
      sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_w t))
        = sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c_w t))) := by
    apply sumN_ext
    intro j hj
    rw [sumN_scale_l S (Phi s j) (fun t => Phi t j * c_w t)]
  calc
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c_w t)))
        = inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_w t))) := by
            rw [h1]
    _ = inv_N * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_w t)) := by
            rw [← mul_assoc, hN]
    _ = inv_N * sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c_w t))) := by
            rw [h3]
    _ = inv_N * sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c_w t))) := by
            rw [sumN_comm N S (fun j t => Phi s j * (Phi t j * c_w t))]
    _ = sumN S (fun t => inv_N * sumN N (fun j => Phi s j * (Phi t j * c_w t))) := by
            rw [sumN_scale_l S inv_N (fun t => sumN N (fun j => Phi s j * (Phi t j * c_w t)))]
    _ = sumN S (fun t => gram_from_Phi N inv_N Phi s t * c_w t) := by
            apply sumN_ext
            intro t ht
            unfold gram_from_Phi
            have hsum :
                sumN N (fun j => Phi s j * (Phi t j * c_w t))
                  = sumN N (fun j => (Phi s j * Phi t j) * c_w t) := by
              apply sumN_ext
              intro j hj
              ring
            rw [hsum, sumN_scale_r N (c_w t) (fun j => Phi s j * Phi t j)]
            ring

end V0185Cert
