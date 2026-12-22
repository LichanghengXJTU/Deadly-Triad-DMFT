import DMFTFoundations

noncomputable section

namespace V0084Cert

open DMFTFoundations

theorem v0084_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (inv_sqrtN inv_N : ℝ) (Phi : Mat) (c_w : Vec)
    (h_sqrt : inv_sqrtN * inv_sqrtN = inv_N) :
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    (S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
      (∀ s, s < N →
        inv_sqrtN * sumN N (fun j => Phi s j *
          (inv_sqrtN * sumN N (fun t => Phi t j * c_w t)))
        =
        sumN N (fun t =>
          (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c_w t))) := by
  have hEq := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  rcases hEq with ⟨h_traj, h_col, h_ac⟩
  refine ⟨h_traj, h_col, ?_⟩
  intro s hs
  let F : ℕ → ℝ := fun j => Phi s j * sumN N (fun t => Phi t j * c_w t)
  have hsum1 :
      sumN N (fun j => Phi s j * (inv_sqrtN * sumN N (fun t => Phi t j * c_w t)))
        = sumN N (fun j => inv_sqrtN * F j) := by
    apply sumN_ext
    intro j hj
    dsimp only [F]
    ring
  have hsum2 :
      sumN N F = sumN N (fun j =>
        sumN N (fun t => Phi s j * (Phi t j * c_w t))) := by
    apply sumN_ext
    intro j hj
    dsimp only [F]
    exact (sumN_scale_l N (Phi s j) (fun t => Phi t j * c_w t)).symm
  have hcomm :
      sumN N (fun j => sumN N (fun t => Phi s j * (Phi t j * c_w t)))
        = sumN N (fun t => sumN N (fun j => Phi s j * (Phi t j * c_w t))) := by
    exact sumN_comm N N (fun j t => Phi s j * (Phi t j * c_w t))
  have hinner : ∀ t,
      sumN N (fun j => Phi s j * (Phi t j * c_w t))
        = (sumN N (fun j => Phi s j * Phi t j)) * c_w t := by
    intro t
    calc
      sumN N (fun j => Phi s j * (Phi t j * c_w t))
          = sumN N (fun j => (Phi s j * Phi t j) * c_w t) := by
            apply sumN_ext
            intro j hj
            ring
      _ = (sumN N (fun j => Phi s j * Phi t j)) * c_w t := by
            exact sumN_scale_r N (c_w t) (fun j => Phi s j * Phi t j)
  have houter :
      sumN N (fun t => sumN N (fun j => Phi s j * (Phi t j * c_w t)))
        = sumN N (fun t =>
            (sumN N (fun j => Phi s j * Phi t j)) * c_w t) := by
    apply sumN_ext
    intro t ht
    exact hinner t
  let G : ℕ → ℝ := fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_w t
  have hfinal :
      sumN N (fun t => (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c_w t)
        = inv_N * sumN N G := by
    rw [← sumN_scale_l N inv_N G]
    apply sumN_ext
    intro t ht
    dsimp only [G]
    ring
  calc
    inv_sqrtN * sumN N (fun j => Phi s j *
        (inv_sqrtN * sumN N (fun t => Phi t j * c_w t)))
      = inv_sqrtN * sumN N (fun j => inv_sqrtN * F j) := by
          rw [hsum1]
    _ = inv_sqrtN * (inv_sqrtN * sumN N F) := by
          rw [sumN_scale_l N inv_sqrtN F]
    _ = inv_N * sumN N F := by
          rw [← mul_assoc, h_sqrt]
    _ = inv_N * sumN N (fun j =>
          sumN N (fun t => Phi s j * (Phi t j * c_w t))) := by
          rw [hsum2]
    _ = inv_N * sumN N (fun t =>
          sumN N (fun j => Phi s j * (Phi t j * c_w t))) := by
          rw [hcomm]
    _ = inv_N * sumN N G := by
          dsimp only [G]
          rw [houter]
    _ = sumN N (fun t =>
          (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c_w t) := by
          exact hfinal.symm

end V0084Cert
