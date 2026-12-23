import DMFTFoundations

noncomputable section

namespace V0246Cert

open DMFTFoundations

theorem v0246_step07_causal_saddle_reduction
    (N M Sdim : ℕ) (KB : KernelBlocks)
    (Bbatch B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (LH dLH LU dLU LQ dLQ H U Q hval rval Fsq : ℝ)
    (Phi : Mat) (inv_sN_phi : ℝ) (cW : Vec) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (deriv (fun t : ℝ =>
        -(Bbatch / 2) * (((LH + t * dLH) * H + 2 * (LU + t * dLU) * U + (LQ + t * dLQ) * Q)) +
        (Bbatch * (((LH + t * dLH) * H + 2 * (LU + t * dLU) * U + (LQ + t * dLQ) * Q)) +
          (H ^ 2 + U ^ 2 + Q ^ 2)) +
        -(Bbatch / 2) * (((LH + t * dLH) * hval + 2 * (LU + t * dLU) * rval +
          (LQ + t * dLQ) * Fsq))) 0 =
      (Bbatch / 2) * dLH * (H - hval) + Bbatch * dLU * (U - rval) +
        (Bbatch / 2) * dLQ * (Q - Fsq)) ∧
    (S_collective_pair B_r OP0 L0 = 0) ∧
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) ∧
    (∀ s : ℕ,
      inv_sN_phi * sumN N
          (fun j => Phi s j *
            (inv_sN_phi * sumN Sdim (fun i => Phi i j * cW i))) =
        sumN Sdim
          (fun i => gram_from_Phi N (inv_sN_phi * inv_sN_phi) Phi s i * cW i)) := by
  dsimp only
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  rcases h16 with ⟨htraj, hpair, hac⟩
  let f : ℝ → ℝ := fun t : ℝ =>
      -(Bbatch / 2) * (((LH + t * dLH) * H + 2 * (LU + t * dLU) * U +
        (LQ + t * dLQ) * Q)) +
      (Bbatch * (((LH + t * dLH) * H + 2 * (LU + t * dLU) * U +
        (LQ + t * dLQ) * Q)) + (H ^ 2 + U ^ 2 + Q ^ 2)) +
      -(Bbatch / 2) * (((LH + t * dLH) * hval + 2 * (LU + t * dLU) * rval +
        (LQ + t * dLQ) * Fsq))
  let C1 : ℝ := (Bbatch / 2) * dLH * (H - hval) +
    Bbatch * dLU * (U - rval) + (Bbatch / 2) * dLQ * (Q - Fsq)
  have hf : f = fun t : ℝ => f 0 + C1 * t := by
    funext t
    dsimp [f, C1]
    ring
  have hderiv_const : HasDerivAt (fun t : ℝ => f 0) 0 0 :=
    hasDerivAt_const (0 : ℝ) (f 0)
  have hderiv_id : HasDerivAt (fun t : ℝ => t) 1 0 :=
    hasDerivAt_id (0 : ℝ)
  have hderiv_lin : HasDerivAt (fun t : ℝ => C1 * t) C1 0 := by
    simpa using hderiv_id.const_mul C1
  have hderiv_sum : HasDerivAt (fun t : ℝ => f 0 + C1 * t) C1 0 := by
    simpa using hderiv_const.add hderiv_lin
  have hgateaux : deriv f 0 = C1 := by
    rw [hf]
    exact hderiv_sum.deriv
  have hgateaux' :
      deriv (fun t : ℝ =>
        -(Bbatch / 2) * (((LH + t * dLH) * H + 2 * (LU + t * dLU) * U +
          (LQ + t * dLQ) * Q)) +
        (Bbatch * (((LH + t * dLH) * H + 2 * (LU + t * dLU) * U +
          (LQ + t * dLQ) * Q)) + (H ^ 2 + U ^ 2 + Q ^ 2)) +
        -(Bbatch / 2) * (((LH + t * dLH) * hval + 2 * (LU + t * dLU) * rval +
          (LQ + t * dLQ) * Fsq))) 0 =
        (Bbatch / 2) * dLH * (H - hval) + Bbatch * dLU * (U - rval) +
          (Bbatch / 2) * dLQ * (Q - Fsq) := by
    simpa [f, C1] using hgateaux
  have hproj : ∀ s : ℕ,
      inv_sN_phi * sumN N
          (fun j => Phi s j *
            (inv_sN_phi * sumN Sdim (fun i => Phi i j * cW i))) =
        sumN Sdim
          (fun i => gram_from_Phi N (inv_sN_phi * inv_sN_phi) Phi s i * cW i) := by
    intro s
    have h1 :
        sumN N (fun j => Phi s j *
            (inv_sN_phi * sumN Sdim (fun i => Phi i j * cW i))) =
          sumN N (fun j => inv_sN_phi *
            sumN Sdim (fun i => Phi s j * (Phi i j * cW i))) := by
      apply sumN_ext
      intro j _
      rw [sumN_scale_l Sdim (Phi s j) (fun i => Phi i j * cW i)]
      ring
    rw [h1]
    rw [sumN_scale_l N inv_sN_phi
      (fun j => sumN Sdim (fun i => Phi s j * (Phi i j * cW i)))]
    rw [← mul_assoc]
    rw [sumN_comm N Sdim
      (fun j i => Phi s j * (Phi i j * cW i))]
    rw [← sumN_scale_l Sdim (inv_sN_phi * inv_sN_phi)
      (fun i => sumN N (fun j => Phi s j * (Phi i j * cW i)))]
    apply sumN_ext
    intro i _
    dsimp only [gram_from_Phi]
    have hinner :
        sumN N (fun j => Phi s j * (Phi i j * cW i)) =
          sumN N (fun j => (Phi s j * Phi i j) * cW i) := by
      apply sumN_ext
      intro j _
      ring
    rw [hinner]
    rw [sumN_scale_r N (cW i) (fun j => Phi s j * Phi i j)]
    ring
  constructor
  · exact hgateaux'
  · constructor
    · exact hpair
    · constructor
      · exact htraj
      · exact hproj

end V0246Cert

end
