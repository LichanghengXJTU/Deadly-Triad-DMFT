import DMFTFoundations

noncomputable section

namespace V0141Cert

open DMFTFoundations

def Step07_w (Sdim : ℕ) (inv_sN : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_sN * sumN Sdim (fun t => Phi t j * c t)

def Step07_V (N Sdim : ℕ) (inv_sN : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun s => inv_sN * sumN N (fun j => Phi s j * Step07_w Sdim inv_sN Phi c j)

theorem v0141_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Sdim : ℕ) (Phi : Mat) (c_w : Vec) (inv_N : ℝ)
    (hN : inv_sN * inv_sN = inv_N) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) ∧
    (S_collective_pair B_r OP0 L0 = 0) ∧
    (∀ s : ℕ, Step07_V N Sdim inv_sN Phi c_w s =
      dot Sdim (fun t => gram_from_Phi N inv_N Phi s t) c_w) := by
  dsimp only
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  have hproj : ∀ s : ℕ,
      Step07_V N Sdim inv_sN Phi c_w s =
        dot Sdim (fun t => gram_from_Phi N inv_N Phi s t) c_w := by
    intro s
    unfold Step07_V Step07_w dot gram_from_Phi
    calc
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * c_w t)))
          = inv_sN * sumN N (fun j => inv_sN * (Phi s j * sumN Sdim (fun t => Phi t j * c_w t))) := by
              apply congrArg (fun z : ℝ => inv_sN * z)
              apply sumN_ext
              intro j hj
              ring
      _ = inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w t))) := by
              rw [sumN_scale_l]
      _ = (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w t)) := by
              ring
      _ = inv_N * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * c_w t)) := by
              rw [hN]
      _ = inv_N * sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * c_w t))) := by
              apply congrArg (fun z : ℝ => inv_N * z)
              apply sumN_ext
              intro j hj
              exact (sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * c_w t)).symm
      _ = inv_N * sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * c_w t))) := by
              apply congrArg (fun z : ℝ => inv_N * z)
              exact sumN_comm N Sdim (fun j t => Phi s j * (Phi t j * c_w t))
      _ = inv_N * sumN Sdim (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_w t) := by
              apply congrArg (fun z : ℝ => inv_N * z)
              apply sumN_ext
              intro t ht
              calc
                sumN N (fun j => Phi s j * (Phi t j * c_w t))
                    = sumN N (fun j => (Phi s j * Phi t j) * c_w t) := by
                        apply sumN_ext
                        intro j hj
                        ring
                _ = (sumN N (fun j => Phi s j * Phi t j)) * c_w t := by
                        exact sumN_scale_r N (c_w t) (fun j => Phi s j * Phi t j)
      _ = sumN Sdim (fun t => (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c_w t) := by
              rw [← sumN_scale_l]
              apply sumN_ext
              intro t ht
              ring
  constructor
  · exact h16.1
  · constructor
    · exact h16.2.1
    · exact hproj

end V0141Cert
