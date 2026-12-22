import DMFTFoundations

noncomputable section

namespace V0009Cert

open DMFTFoundations

theorem v0009_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (inv_sqrt_N : ℝ) (Phi : Mat) (c_w : Vec) :
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
     S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
     (∀ s, s < N →
       inv_sqrt_N * sumN N (fun j => Phi s j *
         (inv_sqrt_N * sumN N (fun t => Phi t j * c_w t))) =
       sumN N (fun t =>
         gram_from_Phi N (inv_sqrt_N * inv_sqrt_N) Phi s t * c_w t))) := by
  have hEq16 :=
    eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at hEq16
  refine ⟨hEq16.1, hEq16.2.1, ?_⟩
  intro s _hs
  have h_swap :
      sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * c_w t))
        = sumN N (fun t =>
            (sumN N (fun j => Phi s j * Phi t j)) * c_w t) := by
    calc
      sumN N (fun j => Phi s j * sumN N (fun t => Phi t j * c_w t))
          = sumN N (fun j =>
              sumN N (fun t => Phi s j * (Phi t j * c_w t))) := by
            apply sumN_ext
            intro j _hj
            exact (sumN_scale_l N (Phi s j) (fun t => Phi t j * c_w t)).symm
      _ = sumN N (fun t =>
            sumN N (fun j => Phi s j * (Phi t j * c_w t))) := by
            exact sumN_comm N N (fun j t => Phi s j * (Phi t j * c_w t))
      _ = sumN N (fun t =>
            (sumN N (fun j => Phi s j * Phi t j)) * c_w t) := by
            apply sumN_ext
            intro t _ht
            calc
              sumN N (fun j => Phi s j * (Phi t j * c_w t))
                  = sumN N (fun j => (Phi s j * Phi t j) * c_w t) := by
                    apply sumN_ext
                    intro j _hj
                    ring
              _ = (sumN N (fun j => Phi s j * Phi t j)) * c_w t := by
                    exact sumN_scale_r N (c_w t)
                      (fun j => Phi s j * Phi t j)
  calc
    inv_sqrt_N * sumN N (fun j => Phi s j *
        (inv_sqrt_N * sumN N (fun t => Phi t j * c_w t)))
        = inv_sqrt_N * sumN N (fun j =>
            inv_sqrt_N * (Phi s j *
              sumN N (fun t => Phi t j * c_w t))) := by
          apply congrArg (fun x : ℝ => inv_sqrt_N * x)
          apply sumN_ext
          intro j _hj
          ring
    _ = inv_sqrt_N * (inv_sqrt_N * sumN N (fun j =>
            Phi s j * sumN N (fun t => Phi t j * c_w t))) := by
          rw [sumN_scale_l N inv_sqrt_N
            (fun j => Phi s j * sumN N (fun t => Phi t j * c_w t))]
    _ = (inv_sqrt_N * inv_sqrt_N) * sumN N (fun j =>
            Phi s j * sumN N (fun t => Phi t j * c_w t)) := by
          ring
    _ = (inv_sqrt_N * inv_sqrt_N) * sumN N (fun t =>
            (sumN N (fun j => Phi s j * Phi t j)) * c_w t) := by
          rw [h_swap]
    _ = sumN N (fun t =>
          ((inv_sqrt_N * inv_sqrt_N) *
            sumN N (fun j => Phi s j * Phi t j)) * c_w t) := by
          calc
            (inv_sqrt_N * inv_sqrt_N) * sumN N (fun t =>
                (sumN N (fun j => Phi s j * Phi t j)) * c_w t)
                = sumN N (fun t =>
                    (inv_sqrt_N * inv_sqrt_N) *
                      ((sumN N (fun j => Phi s j * Phi t j)) * c_w t)) := by
                  exact (sumN_scale_l N (inv_sqrt_N * inv_sqrt_N)
                    (fun t =>
                      (sumN N (fun j => Phi s j * Phi t j)) * c_w t)).symm
            _ = sumN N (fun t =>
                  ((inv_sqrt_N * inv_sqrt_N) *
                    sumN N (fun j => Phi s j * Phi t j)) * c_w t) := by
                  apply sumN_ext
                  intro t _ht
                  ring
    _ = sumN N (fun t =>
          gram_from_Phi N (inv_sqrt_N * inv_sqrt_N) Phi s t * c_w t) := by
          apply sumN_ext
          intro t _ht
          unfold gram_from_Phi
          ring

end V0009Cert
