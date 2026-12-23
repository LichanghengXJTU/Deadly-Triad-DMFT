import DMFTFoundations

noncomputable section

namespace V0237Cert

open DMFTFoundations

def step07_embed (S : ℕ) (alpha : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => alpha * sumN S (fun t => Phi t j * c t)

def step07_lift (N : ℕ) (beta : ℝ) (Phi : Mat) (w : Vec) : Vec :=
  fun s => beta * sumN N (fun j => Phi s j * w j)

def step07_kernelVec (S N : ℕ) (invN : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun s => sumN S (fun t => gram_from_Phi N invN Phi s t * c t)

theorem step07_kernel_gram_identity
    (S N : ℕ) (alpha beta invN : ℝ) (Phi : Mat) (c : Vec)
    (hcoef : alpha * beta = invN) :
    step07_lift N beta Phi (step07_embed S alpha Phi c) =
      step07_kernelVec S N invN Phi c := by
  funext s
  unfold step07_lift step07_embed step07_kernelVec gram_from_Phi
  calc
    beta * sumN N (fun j => Phi s j * (alpha * sumN S (fun t => Phi t j * c t)))
        = beta * sumN N (fun j => alpha * (Phi s j * sumN S (fun t => Phi t j * c t))) := by
            congr 1
            apply sumN_ext
            intro j hj
            ring
    _ = beta * (alpha * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t))) := by
            rw [sumN_scale_l N alpha (fun j => Phi s j * sumN S (fun t => Phi t j * c t))]
    _ = (alpha * beta) * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t)) := by
            ring
    _ = invN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t)) := by
            rw [hcoef]
    _ = invN * sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t))) := by
            congr 1
            apply sumN_ext
            intro j hj
            rw [← sumN_scale_l S (Phi s j) (fun t => Phi t j * c t)]
    _ = invN * sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) := by
            rw [sumN_comm N S (fun j t => Phi s j * (Phi t j * c t))]
    _ = invN * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
            congr 1
            apply sumN_ext
            intro t ht
            calc
              sumN N (fun j => Phi s j * (Phi t j * c t))
                  = sumN N (fun j => (Phi s j * Phi t j) * c t) := by
                      apply sumN_ext
                      intro j hj
                      ring
              _ = sumN N (fun j => Phi s j * Phi t j) * c t := by
                      rw [sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)]
    _ = sumN S (fun t => (invN * sumN N (fun j => Phi s j * Phi t j)) * c t) := by
            rw [← sumN_scale_l S invN (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)]
            apply sumN_ext
            intro t ht
            ring

theorem v0237_step07_causal_saddle_reduction
    (S N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (Phi Psi : Mat)
    (X4 Xhat4 : Param4)
    (alphaN alphaM invN invM : ℝ)
    (hN : alphaN * alphaN = invN)
    (hM : alphaM * alphaM = invM) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    let X3 : Param3 := ⟨X4.p4_w, X4.p4_pi, X4.p4_mu⟩
    let Xhat3 : Param3 := ⟨Xhat4.p4_w, Xhat4.p4_pi, Xhat4.p4_mu⟩
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
     S_collective_pair B_r OP0 L0 = 0 ∧
     S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X3 Xhat3 OP0 L0 =
      -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X3.p_w Xhat3.p_w +
              LUwt * r_wtau N M KB inv_sM Xhat3.p_w X3.p_pi X3.p_mu +
              LUpd * r_piD N M KB inv_sN gamma w_R X3.p_w Xhat3.p_pi +
              LUpt * r_pitau M KB inv_sM X3.p_pi X3.p_mu Xhat3.p_pi +
              LUmd * r_muD N M KB inv_sN gamma w_R X3.p_w Xhat3.p_mu +
              LUmt * r_mutau M KB inv_sM X3.p_pi X3.p_mu Xhat3.p_mu) -
      (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat3.p_w Xhat3.p_w +
                 kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat3.p_pi Xhat3.p_pi +
                 kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat3.p_mu Xhat3.p_mu +
                 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat3.p_w Xhat3.p_pi +
                 2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat3.p_w Xhat3.p_mu +
                 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat3.p_pi Xhat3.p_mu)) ∧
    step07_lift N alphaN Phi (step07_embed S alphaN Phi X4.p4_w) =
      step07_kernelVec S N invN Phi X4.p4_w ∧
    step07_lift M alphaM Psi (step07_embed S alphaM Psi X4.p4_pi) =
      step07_kernelVec S M invM Psi X4.p4_pi ∧
    step07_lift M alphaM Psi (step07_embed S alphaM Psi X4.p4_mu) =
      step07_kernelVec S M invM Psi X4.p4_mu ∧
    step07_lift M alphaM Psi (step07_embed S alphaM Psi X4.p4_aux) =
      step07_kernelVec S M invM Psi X4.p4_aux := by
  dsimp only
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R
    (⟨X4.p4_w, X4.p4_pi, X4.p4_mu⟩ : Param3)
    (⟨Xhat4.p4_w, Xhat4.p4_pi, Xhat4.p4_mu⟩ : Param3)
  dsimp only at h16
  constructor
  · exact h16
  · constructor
    · exact step07_kernel_gram_identity S N alphaN alphaN invN Phi X4.p4_w hN
    · constructor
      · exact step07_kernel_gram_identity S M alphaM alphaM invM Psi X4.p4_pi hM
      · constructor
        · exact step07_kernel_gram_identity S M alphaM alphaM invM Psi X4.p4_mu hM
        · exact step07_kernel_gram_identity S M alphaM alphaM invM Psi X4.p4_aux hM

end V0237Cert
