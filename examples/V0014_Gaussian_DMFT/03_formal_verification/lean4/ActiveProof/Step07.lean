import DMFTFoundations
noncomputable section
namespace V0014Cert
open DMFTFoundations

def sampleKernel (scale : ℝ) (phi : Vec) : Mat :=
  fun i j => scale * (phi i * phi j)

def kernelProjection (n : ℕ) (scale : ℝ) (phi c : Vec) : ℝ :=
  phi n * (scale * dot n phi c)

private theorem kernelProjection_eq (n : ℕ) (scale : ℝ) (phi c : Vec) :
    kernelProjection n scale phi c =
      sumN n (fun j => sampleKernel scale phi n j * c j) := by
  unfold kernelProjection sampleKernel dot
  calc
    phi n * (scale * sumN n (fun j => phi j * c j))
        = phi n * sumN n (fun j => scale * (phi j * c j)) := by
            rw [← sumN_scale_l]
    _ = sumN n (fun j => phi n * (scale * (phi j * c j))) := by
            rw [← sumN_scale_l]
    _ = sumN n (fun j => (scale * (phi n * phi j)) * c j) := by
            apply sumN_ext
            intro j hj
            ring

theorem v0014_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (scale : ℝ) (phi cvec : Vec) :
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    (∀ n, kernelProjection n scale phi cvec =
      sumN n (fun j => sampleKernel scale phi n j * cvec j)) := by
  have h := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h
  constructor
  · exact h.2.1
  constructor
  · exact h.1
  · intro n
    exact kernelProjection_eq n scale phi cvec

end V0014Cert
