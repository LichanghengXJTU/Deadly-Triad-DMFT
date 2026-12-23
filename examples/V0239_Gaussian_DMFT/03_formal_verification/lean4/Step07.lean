import DMFTFoundations

noncomputable section

namespace V0239Cert

open DMFTFoundations

theorem v0239_step07_causal_saddle_reduction
    (N M Sdim : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cwKer : Vec) (invSqrtN invN : ℝ) (s0 : ℕ)
    (hInvN : invSqrtN * invSqrtN = invN) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
        -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
      S_collective_pair B_r OP0 L0 = 0 ∧
      (let wK : Vec := fun j => invSqrtN * sumN Sdim (fun t => Phi t j * cwKer t)
       let VK : Vec := fun r => invSqrtN * sumN N (fun j => Phi r j * wK j)
       VK s0 = sumN Sdim (fun t => gram_from_Phi N invN Phi s0 t * cwKer t)) := by
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16 ⊢
  refine ⟨h16.1, h16.2.1, ?_⟩
  have h1 :
      sumN N (fun j => Phi s0 j *
        (invSqrtN * sumN Sdim (fun t => Phi t j * cwKer t)))
        = invSqrtN * sumN N (fun j =>
            Phi s0 j * sumN Sdim (fun t => Phi t j * cwKer t)) := by
    rw [← sumN_scale_l N invSqrtN
      (fun j => Phi s0 j * sumN Sdim (fun t => Phi t j * cwKer t))]
    apply sumN_ext
    intro j hj
    ring
  have h2 :
      sumN N (fun j =>
        Phi s0 j * sumN Sdim (fun t => Phi t j * cwKer t))
        = sumN Sdim (fun t =>
            sumN N (fun j => Phi s0 j * (Phi t j * cwKer t))) := by
    have h2a :
        sumN N (fun j =>
          Phi s0 j * sumN Sdim (fun t => Phi t j * cwKer t))
          = sumN N (fun j =>
              sumN Sdim (fun t => Phi s0 j * (Phi t j * cwKer t))) := by
      apply sumN_ext
      intro j hj
      exact (sumN_scale_l Sdim (Phi s0 j)
        (fun t => Phi t j * cwKer t)).symm
    rw [h2a]
    exact sumN_comm N Sdim
      (fun j t => Phi s0 j * (Phi t j * cwKer t))
  have h3 :
      sumN Sdim (fun t =>
        sumN N (fun j => Phi s0 j * (Phi t j * cwKer t)))
        = sumN Sdim (fun t =>
            (sumN N (fun j => Phi s0 j * Phi t j)) * cwKer t) := by
    apply sumN_ext
    intro t ht
    calc
      sumN N (fun j => Phi s0 j * (Phi t j * cwKer t))
          = sumN N (fun j => (Phi s0 j * Phi t j) * cwKer t) := by
              apply sumN_ext
              intro j hj
              ring
      _ = (sumN N (fun j => Phi s0 j * Phi t j)) * cwKer t := by
              exact sumN_scale_r N (cwKer t)
                (fun j => Phi s0 j * Phi t j)
  have h4 :
      invN * sumN Sdim (fun t =>
        (sumN N (fun j => Phi s0 j * Phi t j)) * cwKer t)
        = sumN Sdim (fun t =>
            (invN * sumN N (fun j => Phi s0 j * Phi t j)) * cwKer t) := by
    rw [← sumN_scale_l Sdim invN
      (fun t => (sumN N (fun j => Phi s0 j * Phi t j)) * cwKer t)]
    apply sumN_ext
    intro t ht
    ring
  calc
    invSqrtN * sumN N (fun j => Phi s0 j *
        (invSqrtN * sumN Sdim (fun t => Phi t j * cwKer t)))
        = invSqrtN * (invSqrtN * sumN N (fun j =>
            Phi s0 j * sumN Sdim (fun t => Phi t j * cwKer t))) := by
            rw [h1]
    _ = (invSqrtN * invSqrtN) * sumN N (fun j =>
          Phi s0 j * sumN Sdim (fun t => Phi t j * cwKer t)) := by
            ring
    _ = invN * sumN N (fun j =>
          Phi s0 j * sumN Sdim (fun t => Phi t j * cwKer t)) := by
            rw [hInvN]
    _ = invN * sumN Sdim (fun t =>
          sumN N (fun j => Phi s0 j * (Phi t j * cwKer t))) := by
            rw [h2]
    _ = invN * sumN Sdim (fun t =>
          (sumN N (fun j => Phi s0 j * Phi t j)) * cwKer t) := by
            rw [h3]
    _ = sumN Sdim (fun t =>
          (invN * sumN N (fun j => Phi s0 j * Phi t j)) * cwKer t) := by
            exact h4

end V0239Cert
