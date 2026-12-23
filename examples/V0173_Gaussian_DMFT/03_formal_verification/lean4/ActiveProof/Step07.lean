import DMFTFoundations

noncomputable section

namespace V0173Cert

open DMFTFoundations

theorem v0173_step07_causal_saddle_reduction
    (N M Sdim : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cKernel : ℕ → ℝ) (sKernel : ℕ)
    (a inv_N : ℝ) (hGramScale : a * a = inv_N) :
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    a * dot N (fun j => Phi sKernel j)
          (fun j => a * sumN Sdim (fun t => Phi t j * cKernel t)) =
      sumN Sdim (fun t => gram_from_Phi N inv_N Phi sKernel t * cKernel t) := by
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  refine ⟨h16.1, ?_⟩
  refine ⟨h16.2.1, ?_⟩
  dsimp only [dot]
  calc
    a * sumN N (fun j => Phi sKernel j *
        (a * sumN Sdim (fun t => Phi t j * cKernel t))) =
        a * sumN N (fun j => a * (Phi sKernel j *
          sumN Sdim (fun t => Phi t j * cKernel t))) := by
        congr 1
        apply sumN_ext
        intro j hj
        ring
    _ = a * (a * sumN N (fun j => Phi sKernel j *
          sumN Sdim (fun t => Phi t j * cKernel t))) := by
        rw [sumN_scale_l N a (fun j => Phi sKernel j *
          sumN Sdim (fun t => Phi t j * cKernel t))]
    _ = (a * a) * sumN N (fun j => Phi sKernel j *
          sumN Sdim (fun t => Phi t j * cKernel t)) := by
        ring
    _ = (a * a) * sumN N (fun j => sumN Sdim
          (fun t => Phi sKernel j * (Phi t j * cKernel t))) := by
        congr 1
        apply sumN_ext
        intro j hj
        exact (sumN_scale_l Sdim (Phi sKernel j)
          (fun t => Phi t j * cKernel t)).symm
    _ = (a * a) * sumN Sdim (fun t => sumN N
          (fun j => Phi sKernel j * (Phi t j * cKernel t))) := by
        congr 1
        exact sumN_comm N Sdim
          (fun j t => Phi sKernel j * (Phi t j * cKernel t))
    _ = (a * a) * sumN Sdim (fun t =>
          (sumN N (fun j => Phi sKernel j * Phi t j)) * cKernel t) := by
        congr 1
        apply sumN_ext
        intro t ht
        rw [← sumN_scale_r N (cKernel t)
          (fun j => Phi sKernel j * Phi t j)]
        apply sumN_ext
        intro j hj
        ring
    _ = inv_N * sumN Sdim (fun t =>
          (sumN N (fun j => Phi sKernel j * Phi t j)) * cKernel t) := by
        rw [hGramScale]
    _ = sumN Sdim (fun t => inv_N *
          ((sumN N (fun j => Phi sKernel j * Phi t j)) * cKernel t)) := by
        rw [← sumN_scale_l Sdim inv_N
          (fun t => (sumN N (fun j => Phi sKernel j * Phi t j)) * cKernel t)]
    _ = sumN Sdim (fun t =>
          gram_from_Phi N inv_N Phi sKernel t * cKernel t) := by
        apply sumN_ext
        intro t ht
        dsimp only [gram_from_Phi]
        ring

end V0173Cert
