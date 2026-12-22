import DMFTFoundations

noncomputable section

namespace V0014Cert

open DMFTFoundations

def Step07_w (N S : ℕ) (alpha : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => alpha * sumN S (fun t => Phi t j * c t)

def Step07_V (N S : ℕ) (alpha : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun s => alpha * sumN N (fun j => Phi s j * Step07_w N S alpha Phi c j)

def Step07_Kc (N S : ℕ) (invN : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun s => sumN S (fun t => gram_from_Phi N invN Phi s t * c t)

theorem v0014_step07_causal_saddle_reduction
    (N S : ℕ) (KB : KernelBlocks)
    (B_r cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (alpha invN : ℝ) (halpha : alpha * alpha = invN)
    (Phi : Mat) (c_vec : Vec) :
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    ∀ s : ℕ,
      Step07_V N S alpha Phi c_vec s = Step07_Kc N S invN Phi c_vec s := by
  have hEq := eq16_causal_saddle_traj_and_susceptibility_reduction
    N N KB B_r 0 0 0 0 0 0 cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt
    (fun _ => 0)
    (⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ : Param3)
    (⟨fun _ => 0, fun _ => 0, fun _ => 0⟩ : Param3)
  dsimp only at hEq
  refine ⟨hEq.2.1, hEq.1, ?_⟩
  intro s
  unfold Step07_V Step07_Kc Step07_w gram_from_Phi
  have hLeft :
      alpha * sumN N (fun j => Phi s j * (alpha * sumN S (fun t => Phi t j * c_vec t)))
        = (alpha * alpha) * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t)) := by
    have hstep :
        (fun j => Phi s j * (alpha * sumN S (fun t => Phi t j * c_vec t)))
          = (fun j => alpha * (Phi s j * sumN S (fun t => Phi t j * c_vec t))) := by
      funext j
      ring
    rw [hstep, sumN_scale_l]
    ring
  have hInner :
      sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t))
        = sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c_vec t))) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_l S (Phi s j) (fun t => Phi t j * c_vec t)).symm
  have hSwap :
      sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c_vec t)))
        = sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c_vec t))) := by
    exact sumN_comm N S (fun j t => Phi s j * (Phi t j * c_vec t))
  have hFactor :
      sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c_vec t)))
        = sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := by
    apply sumN_ext
    intro t ht
    have hfun :
        (fun j => Phi s j * (Phi t j * c_vec t))
          = (fun j => (Phi s j * Phi t j) * c_vec t) := by
      funext j
      ring
    rw [hfun, sumN_scale_r]
  have hH :
      sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t))
        = sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := by
    rw [hInner, hSwap, hFactor]
  have hScaleInv :
      invN * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t)
        = sumN S (fun t => (invN * sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := by
    have hA :
        sumN S (fun t => invN * ((sumN N (fun j => Phi s j * Phi t j)) * c_vec t))
          = invN * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t) :=
      sumN_scale_l S invN (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t)
    rw [← hA]
    apply sumN_ext
    intro t ht
    ring
  calc
    alpha * sumN N (fun j => Phi s j * (alpha * sumN S (fun t => Phi t j * c_vec t)))
        = (alpha * alpha) * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t)) := hLeft
    _ = invN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c_vec t)) := by
        rw [halpha]
    _ = invN * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := by
        rw [hH]
    _ = sumN S (fun t => (invN * sumN N (fun j => Phi s j * Phi t j)) * c_vec t) := hScaleInv

end V0014Cert
