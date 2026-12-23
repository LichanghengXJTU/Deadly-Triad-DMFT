import DMFTFoundations

noncomputable section

namespace V0249Cert

open DMFTFoundations

def Step07_w_proj (N Sdim : ℕ) (inv_sN : ℝ) (Phi : Mat) (cvec : Vec) : Vec :=
  fun j => inv_sN * sumN Sdim (fun t => Phi t j * cvec t)

def Step07_kernel_proj (N Sdim : ℕ) (inv_sN : ℝ) (Phi : Mat) (cvec : Vec) : Vec :=
  fun s => inv_sN * sumN N (fun j => Phi s j * Step07_w_proj N Sdim inv_sN Phi cvec j)

def Step07_gram_apply (N Sdim : ℕ) (inv_N : ℝ) (Phi : Mat) (cvec : Vec) : Vec :=
  fun s => sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * cvec t)

theorem v0249_step07_causal_saddle_reduction
    (N M Sdim : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cvec : Vec) (inv_N : ℝ)
    (hinv : inv_sN * inv_sN = inv_N) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) ∧
    (S_collective_pair B_r OP0 L0 = 0) ∧
    (Step07_kernel_proj N Sdim inv_sN Phi cvec =
      Step07_gram_apply N Sdim inv_N Phi cvec) := by
  have h16 :=
    eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  have hproj : Step07_kernel_proj N Sdim inv_sN Phi cvec =
      Step07_gram_apply N Sdim inv_N Phi cvec := by
    funext s
    unfold Step07_kernel_proj Step07_w_proj Step07_gram_apply
    calc
      inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cvec t)))
          = inv_sN * sumN N (fun j => (Phi s j * sumN Sdim (fun t => Phi t j * cvec t)) * inv_sN) := by
              apply congrArg (fun z => inv_sN * z)
              apply sumN_ext
              intro j hj
              ring
      _ = inv_sN * (sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t)) * inv_sN) := by
              rw [sumN_scale_r N inv_sN (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t))]
      _ = (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t)) := by
              ring
      _ = inv_N * sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t)) := by
              rw [hinv]
      _ = inv_N * sumN Sdim (fun t => sumN N (fun j => Phi s j * (Phi t j * cvec t))) := by
              have hdist :
                  sumN N (fun j => Phi s j * sumN Sdim (fun t => Phi t j * cvec t)) =
                  sumN N (fun j => sumN Sdim (fun t => Phi s j * (Phi t j * cvec t))) := by
                apply sumN_ext
                intro j hj
                rw [← sumN_scale_l Sdim (Phi s j) (fun t => Phi t j * cvec t)]
              rw [hdist]
              rw [sumN_comm N Sdim (fun j t => Phi s j * (Phi t j * cvec t))]
      _ = sumN Sdim (fun t => inv_N * sumN N (fun j => Phi s j * (Phi t j * cvec t))) := by
              rw [← sumN_scale_l Sdim inv_N (fun t => sumN N (fun j => Phi s j * (Phi t j * cvec t)))]
      _ = sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * cvec t) := by
              apply sumN_ext
              intro t ht
              unfold gram_from_Phi
              have hpair :
                  sumN N (fun j => Phi s j * (Phi t j * cvec t)) =
                  sumN N (fun j => (Phi s j * Phi t j) * cvec t) := by
                apply sumN_ext
                intro j hj
                ring
              rw [hpair]
              rw [sumN_scale_r N (cvec t) (fun j => Phi s j * Phi t j)]
              ring
  dsimp only at h16
  dsimp only
  exact ⟨h16.1, h16.2.1, hproj⟩

end V0249Cert
