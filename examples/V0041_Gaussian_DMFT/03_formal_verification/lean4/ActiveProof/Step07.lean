import DMFTFoundations

noncomputable section

namespace V0041Cert

open DMFTFoundations

def Step07_project (Sdim : ℕ) (scale : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => scale * sumN Sdim (fun s => Phi s j * c s)

def Step07_apply (Ndim : ℕ) (scale : ℝ) (Phi : Mat) (v : Vec) : Vec :=
  fun s => scale * sumN Ndim (fun j => Phi s j * v j)

theorem v0041_step07_causal_saddle_reduction
    (N M Sdim : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (scPhi scPsi : ℝ) (X4 : Param4) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r OP0 L0 = 0 ∧
    (∀ s, Step07_apply N scPhi Phi (Step07_project Sdim scPhi Phi X4.p4_w) s =
      dot Sdim (fun t => gram_from_Phi N (scPhi * scPhi) Phi s t) X4.p4_w) ∧
    (∀ s, Step07_apply M scPsi Psi (Step07_project Sdim scPsi Psi X4.p4_pi) s =
      dot Sdim (fun t => gram_from_Phi M (scPsi * scPsi) Psi s t) X4.p4_pi) ∧
    (∀ s, Step07_apply M scPsi Psi (Step07_project Sdim scPsi Psi X4.p4_aux) s =
      dot Sdim (fun t => gram_from_Phi M (scPsi * scPsi) Psi s t) X4.p4_aux) := by
  let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
  let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
  have hEq := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  rcases hEq with ⟨hTraj, hPair, _hAC⟩
  have hkernel : ∀ (R D : ℕ) (sc : ℝ) (Mtx : Mat) (c : Vec) (s : ℕ),
      Step07_apply R sc Mtx (Step07_project D sc Mtx c) s =
      dot D (fun t => gram_from_Phi R (sc * sc) Mtx s t) c := by
    intro R D sc Mtx c s
    dsimp only [Step07_apply, Step07_project, dot, gram_from_Phi]
    trans (sc * sc) * sumN R (fun j => Mtx s j * sumN D (fun t => Mtx t j * c t))
    · rw [show (fun j => Mtx s j * (sc * sumN D (fun t => Mtx t j * c t))) =
                (fun j => sc * (Mtx s j * sumN D (fun t => Mtx t j * c t))) by
          funext j
          ring]
      rw [sumN_scale_l]
      ring
    · trans (sc * sc) * sumN R (fun j => sumN D (fun t => Mtx s j * (Mtx t j * c t)))
      · congr 1
        apply sumN_ext
        intro j _
        exact (sumN_scale_l D (Mtx s j) (fun t => Mtx t j * c t)).symm
      · trans (sc * sc) * sumN D (fun t => sumN R (fun j => Mtx s j * (Mtx t j * c t)))
        · rw [sumN_comm R D (fun j t => Mtx s j * (Mtx t j * c t))]
        · trans (sc * sc) * sumN D (fun t => (sumN R (fun j => Mtx s j * Mtx t j)) * c t)
          · congr 1
            apply sumN_ext
            intro t _
            trans sumN R (fun j => (Mtx s j * Mtx t j) * c t)
            · apply sumN_ext
              intro j _
              ring
            · exact sumN_scale_r R (c t) (fun j => Mtx s j * Mtx t j)
          · rw [← sumN_scale_l D (sc * sc)
                (fun t => (sumN R (fun j => Mtx s j * Mtx t j)) * c t)]
            apply sumN_ext
            intro t _
            ring
  refine ⟨hTraj, hPair, ?_, ?_, ?_⟩
  · intro s
    exact hkernel N Sdim scPhi Phi X4.p4_w s
  · intro s
    exact hkernel M Sdim scPsi Psi X4.p4_pi s
  · intro s
    exact hkernel M Sdim scPsi Psi X4.p4_aux s

end V0041Cert
