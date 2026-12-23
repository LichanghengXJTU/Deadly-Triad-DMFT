import DMFTFoundations

noncomputable section

namespace V0208Cert

open DMFTFoundations

lemma Step07_kernel_span_projection
    (Sdim N : ℕ) (invN inv_sqrtN : ℝ) (Phi : Mat) (c : Vec)
    (hα : inv_sqrtN * inv_sqrtN = invN) :
    ∀ s, s < Sdim →
      inv_sqrtN * sumN N (fun j => Phi s j *
        (inv_sqrtN * sumN Sdim (fun t => Phi t j * c t))) =
      sumN Sdim (fun t => gram_from_Phi N invN Phi s t * c t) := by
  intro s hs
  let F : ℕ → ℝ := fun j => sumN Sdim (fun t => Phi t j * c t)
  calc
    inv_sqrtN * sumN N (fun j => Phi s j * (inv_sqrtN * F j))
        = inv_sqrtN * sumN N (fun j => inv_sqrtN * (Phi s j * F j)) := by
            apply congrArg (fun x => inv_sqrtN * x)
            apply sumN_ext N
            intro j hj
            ring
    _ = inv_sqrtN * (inv_sqrtN * sumN N (fun j => Phi s j * F j)) := by
            rw [sumN_scale_l N inv_sqrtN (fun j => Phi s j * F j)]
    _ = (inv_sqrtN * inv_sqrtN) * sumN N (fun j => Phi s j * F j) := by
            ring
    _ = invN * sumN N (fun j => Phi s j * F j) := by
            rw [hα]
    _ = invN * sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
            apply congrArg (fun x => invN * x)
            calc
              sumN N (fun j => Phi s j * F j)
                  = sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c t))) := by
                      apply sumN_ext N
                      intro j hj
                      dsimp only [F]
                      rw [← sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c t)]
              _ = sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) := by
                      rw [sumN_comm N Sdim (fun j t => Phi s j * (Phi t j * c t))]
              _ = sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
                      apply sumN_ext Sdim
                      intro t ht
                      calc
                        sumN N (fun j => Phi s j * (Phi t j * c t))
                            = sumN N (fun j => (Phi s j * Phi t j) * c t) := by
                                apply sumN_ext N; intro j hj; ring
                        _ = sumN N (fun j => Phi s j * Phi t j) * c t := by
                                rw [sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)]
    _ = sumN Sdim (fun t => (invN * sumN N (fun j => Phi s j * Phi t j)) * c t) := by
            symm
            calc
              sumN Sdim (fun t => (invN * sumN N (fun j => Phi s j * Phi t j)) * c t)
                  = sumN Sdim (fun t => invN * ((sumN N (fun j => Phi s j * Phi t j)) * c t)) := by
                      apply sumN_ext Sdim; intro t ht; ring
              _ = invN * sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
                      rw [sumN_scale_l Sdim invN (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)]
    _ = sumN Sdim (fun t => gram_from_Phi N invN Phi s t * c t) := by
            apply sumN_ext Sdim
            intro t ht
            rfl

theorem v0208_step07_causal_saddle_reduction
    (Sdim N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (invN inv_sqrtN : ℝ) (Phi : Mat) (c : Vec)
    (hα : inv_sqrtN * inv_sqrtN = invN) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    S_collective_pair B_r OP0 L0 = 0 ∧
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    (∀ s, s < Sdim →
      inv_sqrtN * sumN N (fun j => Phi s j *
        (inv_sqrtN * sumN Sdim (fun t => Phi t j * c t))) =
      sumN Sdim (fun t => gram_from_Phi N invN Phi s t * c t)) := by
  dsimp only
  have hEq := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at hEq
  constructor
  · exact hEq.2.1
  · constructor
    · exact hEq.1
    · exact Step07_kernel_span_projection Sdim N invN inv_sqrtN Phi c hα

end V0208Cert

end
