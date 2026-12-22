import DMFTFoundations

noncomputable section

namespace V0067Cert

open DMFTFoundations

theorem v0067_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3) (Phi : Mat) (c : Vec) :
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
     S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) ∧
    (∀ s : ℕ,
      inv_sN * sumN N (fun j => Phi s j *
        (inv_sN * sumN S (fun t => Phi t j * c t))) =
      sumN S (fun t => gram_from_Phi N (inv_sN ^ 2) Phi s t * c t)) := by
  constructor
  · have h := eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
    dsimp only at h
    exact ⟨h.1, h.2.1⟩
  · intro s
    unfold gram_from_Phi
    calc
      inv_sN * sumN N (fun j => Phi s j *
          (inv_sN * sumN S (fun t => Phi t j * c t))) =
          inv_sN * sumN N (fun j =>
            inv_sN * (Phi s j * sumN S (fun t => Phi t j * c t))) := by
        refine congrArg (fun z : ℝ => inv_sN * z) ?_
        apply sumN_ext
        intro j hj
        ring
      _ = inv_sN * (inv_sN * sumN N (fun j =>
            Phi s j * sumN S (fun t => Phi t j * c t))) := by
        rw [sumN_scale_l]
      _ = inv_sN ^ 2 * sumN N (fun j =>
            Phi s j * sumN S (fun t => Phi t j * c t)) := by
        ring
      _ = inv_sN ^ 2 * sumN N (fun j =>
            sumN S (fun t => Phi s j * (Phi t j * c t))) := by
        refine congrArg (fun z : ℝ => inv_sN ^ 2 * z) ?_
        apply sumN_ext
        intro j hj
        exact (sumN_scale_l S (Phi s j) (fun t => Phi t j * c t)).symm
      _ = inv_sN ^ 2 * sumN S (fun t =>
            sumN N (fun j => Phi s j * (Phi t j * c t))) := by
        rw [sumN_comm N S (fun j t => Phi s j * (Phi t j * c t))]
      _ = inv_sN ^ 2 * sumN S (fun t =>
            sumN N (fun j => (Phi s j * Phi t j) * c t)) := by
        refine congrArg (fun z : ℝ => inv_sN ^ 2 * z) ?_
        apply sumN_ext
        intro t ht
        apply sumN_ext
        intro j hj
        ring
      _ = inv_sN ^ 2 * sumN S (fun t =>
            sumN N (fun j => Phi s j * Phi t j) * c t) := by
        refine congrArg (fun z : ℝ => inv_sN ^ 2 * z) ?_
        apply sumN_ext
        intro t ht
        rw [sumN_scale_r]
      _ = sumN S (fun t =>
            inv_sN ^ 2 * (sumN N (fun j => Phi s j * Phi t j) * c t)) := by
        exact (sumN_scale_l S (inv_sN ^ 2)
          (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)).symm
      _ = sumN S (fun t =>
            (inv_sN ^ 2 * sumN N (fun j => Phi s j * Phi t j)) * c t) := by
        apply sumN_ext
        intro t ht
        ring

end V0067Cert
