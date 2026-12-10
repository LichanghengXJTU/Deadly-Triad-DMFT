import DMFTFoundations

noncomputable section

namespace V0003Cert

open DMFTFoundations

def gateauxDiff
    (Bbatch LH0 LU0 LQ0 dLH dLU dLQ Hfield Ufield Qfield hval rval Fsq t : ℝ) : ℝ :=
  let LHt := LH0 + t * dLH
  let LUt := LU0 + t * dLU
  let LQt := LQ0 + t * dLQ
  (Bbatch / 2) * LHt * Hfield + Bbatch * LUt * Ufield + (Bbatch / 2) * LQt * Qfield
    + (-(Bbatch / 2) * LHt * hval - Bbatch * LUt * rval - (Bbatch / 2) * LQt * Fsq)
    + ((Bbatch / 2) * LH0 * (hval - Hfield) + Bbatch * LU0 * (rval - Ufield) + (Bbatch / 2) * LQ0 * (Fsq - Qfield))

def wSpan (D R : ℕ) (scale : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun i => scale * sumN D (fun k => Phi i k * (scale * sumN R (fun j => Phi j k * c j)))

def phiKernel (D : ℕ) (Phi : Mat) : Mat :=
  fun i j => (1 / (D : ℝ)) * sumN D (fun k => Phi i k * Phi j k)

private theorem phi_projection_identity
    (D R : ℕ) (scale : ℝ) (hscale : scale * scale = 1 / (D : ℝ))
    (Phi : Mat) (c : Vec) (i : ℕ) :
    wSpan D R scale Phi c i =
      sumN R (fun j => phiKernel D Phi i j * c j) := by
  unfold wSpan phiKernel
  calc
    scale * sumN D (fun k => Phi i k * (scale * sumN R (fun j => Phi j k * c j)))
        = scale * sumN D (fun k => scale * sumN R (fun j => Phi i k * Phi j k * c j)) := by
          congr 1
          apply sumN_ext
          intro k hk
          have h1 : Phi i k * sumN R (fun j => Phi j k * c j) =
              sumN R (fun j => Phi i k * (Phi j k * c j)) := by
            exact (sumN_scale_l R (Phi i k) (fun j => Phi j k * c j)).symm
          calc
            Phi i k * (scale * sumN R (fun j => Phi j k * c j))
                = scale * (Phi i k * sumN R (fun j => Phi j k * c j)) := by ring
            _ = scale * sumN R (fun j => Phi i k * (Phi j k * c j)) := by
                rw [h1]
            _ = scale * sumN R (fun j => Phi i k * Phi j k * c j) := by
                congr 1
                apply sumN_ext
                intro j hj
                ring
    _ = (scale * scale) * sumN D (fun k => sumN R (fun j => Phi i k * Phi j k * c j)) := by
          have h2 : sumN D (fun k => scale * sumN R (fun j => Phi i k * Phi j k * c j)) =
              scale * sumN D (fun k => sumN R (fun j => Phi i k * Phi j k * c j)) := by
            exact sumN_scale_l D scale (fun k => sumN R (fun j => Phi i k * Phi j k * c j))
          calc
            scale * sumN D (fun k => scale * sumN R (fun j => Phi i k * Phi j k * c j))
                = scale * (scale * sumN D (fun k => sumN R (fun j => Phi i k * Phi j k * c j))) := by
                    rw [h2]
            _ = (scale * scale) * sumN D (fun k => sumN R (fun j => Phi i k * Phi j k * c j)) := by
                    ring
    _ = (1 / (D : ℝ)) * sumN D (fun k => sumN R (fun j => Phi i k * Phi j k * c j)) := by
          rw [hscale]
    _ = (1 / (D : ℝ)) * sumN R (fun j => sumN D (fun k => Phi i k * Phi j k * c j)) := by
          have hcomm : sumN D (fun k => sumN R (fun j => Phi i k * Phi j k * c j)) =
              sumN R (fun j => sumN D (fun k => Phi i k * Phi j k * c j)) := by
            exact sumN_comm D R (fun k j => Phi i k * Phi j k * c j)
          rw [hcomm]
    _ = sumN R (fun j => (1 / (D : ℝ)) * sumN D (fun k => Phi i k * Phi j k * c j)) := by
          have hscaleSum : (1 / (D : ℝ)) * sumN R (fun j => sumN D (fun k => Phi i k * Phi j k * c j)) =
              sumN R (fun j => (1 / (D : ℝ)) * sumN D (fun k => Phi i k * Phi j k * c j)) := by
            exact (sumN_scale_l R (1 / (D : ℝ)) (fun j => sumN D (fun k => Phi i k * Phi j k * c j))).symm
          rw [hscaleSum]
    _ = sumN R (fun j => ((1 / (D : ℝ)) * sumN D (fun k => Phi i k * Phi j k)) * c j) := by
          apply sumN_ext
          intro j hj
          have hsr : sumN D (fun k => Phi i k * Phi j k * c j) =
              sumN D (fun k => Phi i k * Phi j k) * c j := by
            exact sumN_scale_r D (c j) (fun k => Phi i k * Phi j k)
          calc
            (1 / (D : ℝ)) * sumN D (fun k => Phi i k * Phi j k * c j)
                = (1 / (D : ℝ)) * (sumN D (fun k => Phi i k * Phi j k) * c j) := by
                    rw [hsr]
            _ = ((1 / (D : ℝ)) * sumN D (fun k => Phi i k * Phi j k)) * c j := by ring

theorem v0003_step07_causal_saddle_reduction
    (N M B D R : ℕ)
    (Bbatch LH0 LU0 LQ0 dLH dLU dLQ Hfield Ufield Qfield hval rval Fsq t : ℝ)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (KB : KernelBlocks) (w_R : Vec) (X Xhat : Param3)
    (scale_w scale_pi : ℝ) (Phi Psi : Mat) (cwVec cpiVec : Vec)
    (hscale_w : scale_w * scale_w = 1 / (D : ℝ))
    (hscale_pi : scale_pi * scale_pi = 1 / (D : ℝ))
    (hkmu : kmu = 0) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (gateauxDiff Bbatch LH0 LU0 LQ0 dLH dLU dLQ Hfield Ufield Qfield hval rval Fsq t =
      gateauxDiff Bbatch LH0 LU0 LQ0 dLH dLU dLQ Hfield Ufield Qfield hval rval Fsq 0
      + t * ((Bbatch / 2) * dLH * (Hfield - hval) + Bbatch * dLU * (Ufield - rval) + (Bbatch / 2) * dLQ * (Qfield - Fsq))) ∧
    S_collective_pair B_r OP0 L0 = 0 ∧
    (∀ i, wSpan D R scale_w Phi cwVec i =
      sumN R (fun j => phiKernel D Phi i j * cwVec j)) ∧
    (∀ i, wSpan D R scale_pi Psi cpiVec i =
      sumN R (fun j => phiKernel D Psi i j * cpiVec j)) ∧
    kmu / Real.sqrt (B : ℝ) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold gateauxDiff
    dsimp only
    ring
  · have h := eq16_causal_saddle_traj_and_susceptibility_reduction N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
    dsimp only at h
    rcases h with ⟨_, hpair, _⟩
    exact hpair
  · intro i
    exact phi_projection_identity D R scale_w hscale_w Phi cwVec i
  · intro i
    exact phi_projection_identity D R scale_pi hscale_pi Psi cpiVec i
  · simp [hkmu]

end V0003Cert
