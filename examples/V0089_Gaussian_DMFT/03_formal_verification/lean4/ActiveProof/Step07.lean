import DMFTFoundations

noncomputable section

namespace V0089Cert

open DMFTFoundations

theorem v0089_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM inv_N gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec)
    (hscale : inv_sN * inv_sN = inv_N) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r OP0 L0 = 0 ∧
    (∀ r, r < S →
      inv_sN * sumN N (fun j => Phi r j * (inv_sN * sumN S (fun t => Phi t j * c t)))
      = dot S (fun t => gram_from_Phi N inv_N Phi r t) c) := by
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact h16.1
  · exact h16.2.1
  · intro r hr
    unfold gram_from_Phi dot
    have hpoint : ∀ j, j < N →
        Phi r j * (inv_sN * sumN S (fun t => Phi t j * c t)) =
        inv_sN * (Phi r j * sumN S (fun t => Phi t j * c t)) := by
      intro j hj
      ring
    have hN1 :
        sumN N (fun j => Phi r j * (inv_sN * sumN S (fun t => Phi t j * c t))) =
        sumN N (fun j => inv_sN * (Phi r j * sumN S (fun t => Phi t j * c t))) :=
      sumN_ext N _ _ hpoint
    have hinner : ∀ j, j < N →
        Phi r j * sumN S (fun t => Phi t j * c t) =
        sumN S (fun t => Phi r j * (Phi t j * c t)) := by
      intro j hj
      exact (sumN_scale_l S (Phi r j) (fun t => Phi t j * c t)).symm
    have hN2 :
        sumN N (fun j => Phi r j * sumN S (fun t => Phi t j * c t)) =
        sumN N (fun j => sumN S (fun t => Phi r j * (Phi t j * c t))) :=
      sumN_ext N _ _ hinner
    have hcomm :
        sumN N (fun j => sumN S (fun t => Phi r j * (Phi t j * c t))) =
        sumN S (fun t => sumN N (fun j => Phi r j * (Phi t j * c t))) :=
      sumN_comm N S (fun j t => Phi r j * (Phi t j * c t))
    have hfac : ∀ t, t < S →
        sumN N (fun j => Phi r j * (Phi t j * c t)) =
        sumN N (fun j => Phi r j * Phi t j) * c t := by
      intro t ht
      have hp : ∀ j, j < N →
          Phi r j * (Phi t j * c t) = (Phi r j * Phi t j) * c t := by
        intro j hj
        ring
      have h1 := sumN_ext N
        (fun j => Phi r j * (Phi t j * c t))
        (fun j => (Phi r j * Phi t j) * c t) hp
      rw [h1]
      exact sumN_scale_r N (c t) (fun j => Phi r j * Phi t j)
    have hS1 :
        sumN S (fun t => sumN N (fun j => Phi r j * (Phi t j * c t))) =
        sumN S (fun t => sumN N (fun j => Phi r j * Phi t j) * c t) :=
      sumN_ext S _ _ hfac
    have hOut :
        inv_N * sumN S (fun t => sumN N (fun j => Phi r j * Phi t j) * c t) =
        sumN S (fun t => inv_N * (sumN N (fun j => Phi r j * Phi t j) * c t)) :=
      (sumN_scale_l S inv_N (fun t => sumN N (fun j => Phi r j * Phi t j) * c t)).symm
    have hfin : ∀ t, t < S →
        inv_N * (sumN N (fun j => Phi r j * Phi t j) * c t) =
        (inv_N * sumN N (fun j => Phi r j * Phi t j)) * c t := by
      intro t ht
      ring
    have hS2 :
        sumN S (fun t => inv_N * (sumN N (fun j => Phi r j * Phi t j) * c t)) =
        sumN S (fun t => (inv_N * sumN N (fun j => Phi r j * Phi t j)) * c t) :=
      sumN_ext S _ _ hfin
    calc
      inv_sN * sumN N (fun j => Phi r j * (inv_sN * sumN S (fun t => Phi t j * c t)))
          = inv_sN * sumN N (fun j => inv_sN * (Phi r j * sumN S (fun t => Phi t j * c t))) := by
              rw [hN1]
      _ = inv_sN * (inv_sN * sumN N (fun j => Phi r j * sumN S (fun t => Phi t j * c t))) := by
              rw [sumN_scale_l N inv_sN (fun j => Phi r j * sumN S (fun t => Phi t j * c t))]
      _ = (inv_sN * inv_sN) * sumN N (fun j => Phi r j * sumN S (fun t => Phi t j * c t)) := by
              ring
      _ = inv_N * sumN N (fun j => Phi r j * sumN S (fun t => Phi t j * c t)) := by
              rw [hscale]
      _ = inv_N * sumN N (fun j => sumN S (fun t => Phi r j * (Phi t j * c t))) := by
              rw [hN2]
      _ = inv_N * sumN S (fun t => sumN N (fun j => Phi r j * (Phi t j * c t))) := by
              rw [hcomm]
      _ = inv_N * sumN S (fun t => sumN N (fun j => Phi r j * Phi t j) * c t) := by
              rw [hS1]
      _ = sumN S (fun t => inv_N * (sumN N (fun j => Phi r j * Phi t j) * c t)) := by
              rw [hOut]
      _ = sumN S (fun t => (inv_N * sumN N (fun j => Phi r j * Phi t j)) * c t) := by
              rw [hS2]

end V0089Cert
