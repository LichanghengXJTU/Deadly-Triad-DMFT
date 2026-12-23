import DMFTFoundations

noncomputable section

namespace V0241Cert

open DMFTFoundations

theorem v0241_step07_causal_saddle_reduction
    (S N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ) (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c_w : Vec) :
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) ∧
    (S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) ∧
    (∀ s : ℕ,
      inv_sN * sumN N (fun j => Phi s j *
        (inv_sN * sumN S (fun t => Phi t j * c_w t))) =
      sumN S (fun t =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t)) := by
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  rcases h16 with ⟨h_traj, h_rest⟩
  rcases h_rest with ⟨h_pair, h_ac⟩
  refine ⟨h_traj, ?_⟩
  refine ⟨h_pair, ?_⟩
  intro s
  have step1 :
      inv_sN * sumN N (fun j => Phi s j *
        (inv_sN * sumN S (fun t => Phi t j * c_w t))) =
      (inv_sN * inv_sN) * sumN N (fun j =>
        Phi s j * sumN S (fun t => Phi t j * c_w t)) := by
    have h1 :
        sumN N (fun j => Phi s j *
          (inv_sN * sumN S (fun t => Phi t j * c_w t))) =
        inv_sN * sumN N (fun j =>
          Phi s j * sumN S (fun t => Phi t j * c_w t)) := by
      have h1a :
          sumN N (fun j => Phi s j *
            (inv_sN * sumN S (fun t => Phi t j * c_w t))) =
          sumN N (fun j => inv_sN *
            (Phi s j * sumN S (fun t => Phi t j * c_w t))) := by
        apply sumN_ext
        intro j hj
        ring
      rw [h1a]
      exact sumN_scale_l N inv_sN (fun j =>
        Phi s j * sumN S (fun t => Phi t j * c_w t))
    rw [h1]
    ring
  have step2 :
      (inv_sN * inv_sN) * sumN N (fun j =>
        Phi s j * sumN S (fun t => Phi t j * c_w t)) =
      (inv_sN * inv_sN) * sumN S (fun t =>
        sumN N (fun j => Phi s j * (Phi t j * c_w t))) := by
    have hdouble :
        sumN N (fun j => Phi s j *
          sumN S (fun t => Phi t j * c_w t)) =
        sumN N (fun j => sumN S (fun t =>
          Phi s j * (Phi t j * c_w t))) := by
      apply sumN_ext
      intro j hj
      exact (sumN_scale_l S (Phi s j)
        (fun t => Phi t j * c_w t)).symm
    have hcomm :
        sumN N (fun j => sumN S (fun t =>
          Phi s j * (Phi t j * c_w t))) =
        sumN S (fun t => sumN N (fun j =>
          Phi s j * (Phi t j * c_w t))) := by
      exact sumN_comm N S (fun j t => Phi s j * (Phi t j * c_w t))
    rw [hdouble, hcomm]
  have hRt : ∀ t : ℕ,
      gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t =
      (inv_sN * inv_sN) * sumN N (fun j =>
        Phi s j * (Phi t j * c_w t)) := by
    intro t
    change ((inv_sN * inv_sN) *
        sumN N (fun j => Phi s j * Phi t j)) * c_w t =
      (inv_sN * inv_sN) * sumN N (fun j =>
        Phi s j * (Phi t j * c_w t))
    have hc :
        sumN N (fun j => Phi s j * (Phi t j * c_w t)) =
        sumN N (fun j => Phi s j * Phi t j) * c_w t := by
      rw [← sumN_scale_r N (c_w t) (fun j => Phi s j * Phi t j)]
      apply sumN_ext
      intro j hj
      ring
    rw [hc]
    ring
  have step3 :
      (inv_sN * inv_sN) * sumN S (fun t =>
        sumN N (fun j => Phi s j * (Phi t j * c_w t))) =
      sumN S (fun t =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t) := by
    rw [← sumN_scale_l S (inv_sN * inv_sN) (fun t =>
      sumN N (fun j => Phi s j * (Phi t j * c_w t)))]
    apply sumN_ext
    intro t ht
    exact (hRt t).symm
  calc
    inv_sN * sumN N (fun j => Phi s j *
      (inv_sN * sumN S (fun t => Phi t j * c_w t))) =
      (inv_sN * inv_sN) * sumN N (fun j =>
        Phi s j * sumN S (fun t => Phi t j * c_w t)) := step1
    _ = (inv_sN * inv_sN) * sumN S (fun t =>
        sumN N (fun j => Phi s j * (Phi t j * c_w t))) := step2
    _ = sumN S (fun t =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w t) := step3

end V0241Cert
