import DMFTFoundations

noncomputable section

namespace V0134Cert

open DMFTFoundations

theorem v0134_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (inv_N inv_sqrtN : ℝ) (Phi : Mat) (c_proj : Vec) (S : ℕ)
    (h_invN : inv_sqrtN * inv_sqrtN = inv_N) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
        -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
      S_collective_pair B_r OP0 L0 = 0 ∧
      ∀ s, s < S →
        inv_sqrtN * sumN N
            (fun j => Phi s j *
              (inv_sqrtN * sumN S (fun t => Phi t j * c_proj t))) =
          sumN S (fun t => gram_from_Phi N inv_N Phi s t * c_proj t)) := by
  dsimp only
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  refine ⟨h16.1, h16.2.1, ?_⟩
  intro s hs
  have hrow : ∀ j : ℕ,
      Phi s j * (inv_sqrtN * sumN S (fun t => Phi t j * c_proj t)) =
        sumN S (fun t => Phi s j * (inv_sqrtN * (Phi t j * c_proj t))) := by
    intro j
    rw [← sumN_scale_l S inv_sqrtN (fun t => Phi t j * c_proj t)]
    rw [← sumN_scale_l S (Phi s j) (fun t => inv_sqrtN * (Phi t j * c_proj t))]
  have hsum1 :
      sumN N (fun j => Phi s j * (inv_sqrtN * sumN S (fun t => Phi t j * c_proj t))) =
        sumN N (fun j => sumN S (fun t => Phi s j * (inv_sqrtN * (Phi t j * c_proj t)))) := by
    apply sumN_ext N
    intro j hj
    exact hrow j
  calc
    inv_sqrtN * sumN N
        (fun j => Phi s j * (inv_sqrtN * sumN S (fun t => Phi t j * c_proj t)))
        = inv_sqrtN * sumN N
            (fun j => sumN S
              (fun t => Phi s j * (inv_sqrtN * (Phi t j * c_proj t)))) := by
          rw [hsum1]
    _ = inv_sqrtN * sumN S
          (fun t => sumN N
            (fun j => Phi s j * (inv_sqrtN * (Phi t j * c_proj t)))) := by
          rw [sumN_comm N S
            (fun j t => Phi s j * (inv_sqrtN * (Phi t j * c_proj t)))]
    _ = sumN S
          (fun t => inv_sqrtN * sumN N
            (fun j => Phi s j * (inv_sqrtN * (Phi t j * c_proj t)))) := by
          rw [← sumN_scale_l S inv_sqrtN
            (fun t => sumN N
              (fun j => Phi s j * (inv_sqrtN * (Phi t j * c_proj t))))]
    _ = sumN S (fun t => gram_from_Phi N inv_N Phi s t * c_proj t) := by
          apply sumN_ext S
          intro t ht
          unfold gram_from_Phi
          have hpt :
              sumN N (fun j => Phi s j * (inv_sqrtN * (Phi t j * c_proj t))) =
                (inv_sqrtN * c_proj t) * sumN N (fun j => Phi s j * Phi t j) := by
            have heq : ∀ j, j < N →
                Phi s j * (inv_sqrtN * (Phi t j * c_proj t)) =
                  (inv_sqrtN * c_proj t) * (Phi s j * Phi t j) := by
              intro j hj
              ring
            calc
              sumN N (fun j => Phi s j * (inv_sqrtN * (Phi t j * c_proj t))) =
                  sumN N (fun j => (inv_sqrtN * c_proj t) * (Phi s j * Phi t j)) := by
                    apply sumN_ext N
                    intro j hj
                    exact heq j hj
              _ = (inv_sqrtN * c_proj t) * sumN N (fun j => Phi s j * Phi t j) := by
                    rw [sumN_scale_l N (inv_sqrtN * c_proj t)
                      (fun j => Phi s j * Phi t j)]
          rw [hpt]
          calc
            inv_sqrtN * ((inv_sqrtN * c_proj t) *
                sumN N (fun j => Phi s j * Phi t j)) =
                (inv_sqrtN * inv_sqrtN) *
                  (sumN N (fun j => Phi s j * Phi t j) * c_proj t) := by
                  ring
            _ = inv_N *
                  (sumN N (fun j => Phi s j * Phi t j) * c_proj t) := by
                  rw [h_invN]
            _ = (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c_proj t := by
                  ring

end V0134Cert
