import DMFTFoundations

noncomputable section

namespace V0122Cert

open DMFTFoundations

def Step07_scaleVec (a : ℝ) (v : Vec) : Vec := fun i => a * v i

def Step07_phiT_mul (N S : ℕ) (Phi : Mat) (c : Vec) : Vec :=
  fun n => sumN S (fun s => Phi s n * c s)

def Step07_phi_mul (S N : ℕ) (Phi : Mat) (v : Vec) : Vec :=
  fun s => sumN N (fun n => Phi s n * v n)

def Step07_kernelApply (S N : ℕ) (inv_N : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun s => sumN S (fun t => gram_from_Phi N inv_N Phi s t * c t)

theorem v0122_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (X4 : Param4) (Phi Psi : Mat) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    S_collective_pair B_r OP0 L0 = 0 ∧
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    (∀ s : ℕ,
      (Step07_scaleVec inv_sN
        (Step07_phi_mul S N Phi
          (Step07_scaleVec inv_sN
            (Step07_phiT_mul N S Phi X4.p4_w)))) s =
      (Step07_kernelApply S N (inv_sN * inv_sN) Phi X4.p4_w) s) ∧
    (∀ s : ℕ,
      (Step07_scaleVec inv_sM
        (Step07_phi_mul S M Psi
          (Step07_scaleVec inv_sM
            (Step07_phiT_mul M S Psi X4.p4_pi)))) s =
      (Step07_kernelApply S M (inv_sM * inv_sM) Psi X4.p4_pi) s) ∧
    (∀ s : ℕ,
      (Step07_scaleVec inv_sM
        (Step07_phi_mul S M Psi
          (Step07_scaleVec inv_sM
            (Step07_phiT_mul M S Psi X4.p4_aux)))) s =
      (Step07_kernelApply S M (inv_sM * inv_sM) Psi X4.p4_aux) s) := by
  dsimp only
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  have htraj := h16.1
  have hpair := h16.2.1
  have hproj_general :
      ∀ (K L : ℕ) (inv : ℝ) (A : Mat) (c : Vec) (s : ℕ),
        (Step07_scaleVec inv
          (Step07_phi_mul L K A
            (Step07_scaleVec inv
              (Step07_phiT_mul K L A c)))) s =
        (Step07_kernelApply L K (inv * inv) A c) s := by
    intro K L inv A c s
    unfold Step07_scaleVec Step07_phi_mul Step07_phiT_mul Step07_kernelApply gram_from_Phi
    have h1 :
        sumN K (fun n => A s n * (inv * sumN L (fun t => A t n * c t))) =
        inv * sumN K (fun n => A s n * sumN L (fun t => A t n * c t)) := by
      rw [← sumN_scale_l K inv (fun n => A s n * sumN L (fun t => A t n * c t))]
      apply sumN_ext
      intro n hn
      ring
    have h2 :
        sumN K (fun n => A s n * sumN L (fun t => A t n * c t)) =
        sumN K (fun n => sumN L (fun t => A s n * (A t n * c t))) := by
      apply sumN_ext
      intro n hn
      exact (sumN_scale_l L (A s n) (fun t => A t n * c t)).symm
    have h3 :
        sumN K (fun n => sumN L (fun t => A s n * (A t n * c t))) =
        sumN L (fun t => sumN K (fun n => A s n * (A t n * c t))) :=
      sumN_comm K L (fun n t => A s n * (A t n * c t))
    have h4 :
        sumN L (fun t => sumN K (fun n => A s n * (A t n * c t))) =
        sumN L (fun t => sumN K (fun n => A s n * A t n) * c t) := by
      apply sumN_ext
      intro t ht
      have ht1 :
          sumN K (fun n => A s n * (A t n * c t)) =
          sumN K (fun n => (A s n * A t n) * c t) := by
        apply sumN_ext
        intro n hn
        ring
      calc
        sumN K (fun n => A s n * (A t n * c t))
            = sumN K (fun n => (A s n * A t n) * c t) := ht1
        _ = sumN K (fun n => A s n * A t n) * c t :=
              sumN_scale_r K (c t) (fun n => A s n * A t n)
    have hR :
        sumN L (fun t => ((inv * inv) * sumN K (fun n => A s n * A t n)) * c t) =
        (inv * inv) * sumN L (fun t => sumN K (fun n => A s n * A t n) * c t) := by
      rw [← sumN_scale_l L (inv * inv)
        (fun t => sumN K (fun n => A s n * A t n) * c t)]
      apply sumN_ext
      intro t ht
      ring
    calc
      inv * sumN K (fun n => A s n * (inv * sumN L (fun t => A t n * c t)))
          = inv * (inv * sumN K (fun n => A s n * sumN L (fun t => A t n * c t))) := by
              rw [h1]
      _ = (inv * inv) * sumN K (fun n => A s n * sumN L (fun t => A t n * c t)) := by
              ring
      _ = (inv * inv) * sumN K (fun n => sumN L (fun t => A s n * (A t n * c t))) := by
              rw [h2]
      _ = (inv * inv) * sumN L (fun t => sumN K (fun n => A s n * (A t n * c t))) := by
              rw [h3]
      _ = (inv * inv) * sumN L (fun t => sumN K (fun n => A s n * A t n) * c t) := by
              rw [h4]
      _ = sumN L (fun t => ((inv * inv) * sumN K (fun n => A s n * A t n)) * c t) :=
              hR.symm
  refine ⟨hpair, htraj, ?_, ?_, ?_⟩
  · exact hproj_general N S inv_sN Phi X4.p4_w
  · exact hproj_general M S inv_sM Psi X4.p4_pi
  · exact hproj_general M S inv_sM Psi X4.p4_aux

end V0122Cert
