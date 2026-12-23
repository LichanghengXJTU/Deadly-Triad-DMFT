import DMFTFoundations

noncomputable section

namespace V0169Cert

open DMFTFoundations

theorem v0169_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ) (w_R : Vec) (X Xhat : Param3)
    (Sdim : ℕ) (Phi : Mat) (cwv : Vec) (inv_N : ℝ)
    (h_sN_sq : inv_sN * inv_sN = inv_N) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
     S_collective_pair B_r OP0 L0 = 0) ∧
    (∀ s : ℕ,
      inv_sN * sumN N (fun j => Phi s j *
        (inv_sN * sumN Sdim (fun t => Phi t j * cwv t)))
      = sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * cwv t)) := by
  dsimp only
  constructor
  · have h := eq16_causal_saddle_traj_and_susceptibility_reduction N M KB
      B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
    exact ⟨h.1, h.2.1⟩
  · intro s
    calc
      inv_sN * sumN N (fun j => Phi s j *
          (inv_sN * sumN Sdim (fun t => Phi t j * cwv t)))
          = inv_sN * sumN N (fun j => inv_sN *
              (Phi s j * sumN Sdim (fun t => Phi t j * cwv t))) := by
              congr 1
              apply sumN_ext
              intro j hj
              ring
      _ = inv_sN * (inv_sN *
              sumN N (fun j => Phi s j *
                sumN Sdim (fun t => Phi t j * cwv t))) := by
              rw [sumN_scale_l]
      _ = inv_N * sumN N (fun j => Phi s j *
                sumN Sdim (fun t => Phi t j * cwv t)) := by
              rw [← mul_assoc, h_sN_sq]
      _ = inv_N * sumN N (fun j =>
                sumN Sdim (fun t => Phi s j * (Phi t j * cwv t))) := by
              congr 1
              apply sumN_ext
              intro j hj
              rw [← sumN_scale_l Sdim (Phi s j)
                (fun t => Phi t j * cwv t)]
      _ = inv_N * sumN Sdim (fun t =>
                sumN N (fun j => Phi s j * (Phi t j * cwv t))) := by
              rw [sumN_comm N Sdim
                (fun j t => Phi s j * (Phi t j * cwv t))]
      _ = inv_N * sumN Sdim (fun t =>
                sumN N (fun j => (Phi s j * Phi t j) * cwv t)) := by
              congr 1
              apply sumN_ext
              intro t ht
              apply sumN_ext
              intro j hj
              ring
      _ = inv_N * sumN Sdim (fun t =>
                (sumN N (fun j => Phi s j * Phi t j)) * cwv t) := by
              congr 1
              apply sumN_ext
              intro t ht
              exact sumN_scale_r N (cwv t) (fun j => Phi s j * Phi t j)
      _ = sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * cwv t) := by
              rw [← sumN_scale_l Sdim inv_N
                (fun t => (sumN N (fun j => Phi s j * Phi t j)) * cwv t)]
              apply sumN_ext
              intro t ht
              unfold gram_from_Phi
              ring

end V0169Cert

end
