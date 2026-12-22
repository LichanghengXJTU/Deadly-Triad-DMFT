import DMFTFoundations

noncomputable section

namespace V0056Cert

open DMFTFoundations

def Step07_toParam3 (Y : Param4) : Param3 :=
  ⟨Y.p4_w, Y.p4_pi, Y.p4_mu⟩

def Step07_wVector (N S : ℕ) (inv_sN : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_sN * sumN S (fun s => Phi s j * c s)

def Step07_projected (N S : ℕ) (inv_sN : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun s => inv_sN * sumN N (fun j => Phi s j * Step07_wVector N S inv_sN Phi c j)

lemma Step07_projected_eq_gram
    (N S : ℕ) (inv_sN inv_N : ℝ) (Phi : Mat) (c : Vec)
    (h_sq : inv_sN * inv_sN = inv_N) (s : ℕ) :
    Step07_projected N S inv_sN Phi c s =
      sumN S (fun t => gram_from_Phi N inv_N Phi s t * c t) := by
  unfold Step07_projected Step07_wVector gram_from_Phi
  have hA :
      sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t)))
        = sumN N (fun j => inv_sN * (Phi s j * sumN S (fun t => Phi t j * c t))) := by
    apply sumN_ext
    intro j hj
    ring
  have hB :
      sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t))
        = sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t))) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_l S (Phi s j) (fun t => Phi t j * c t)).symm
  have hC :
      sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t)))
        = sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) := by
    exact sumN_comm N S (fun j t => Phi s j * (Phi t j * c t))
  have hD :
      sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))
        = sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
    apply sumN_ext
    intro t ht
    calc
      sumN N (fun j => Phi s j * (Phi t j * c t))
          = sumN N (fun j => (Phi s j * Phi t j) * c t) := by
              apply sumN_ext
              intro j hj
              ring
      _ = (sumN N (fun j => Phi s j * Phi t j)) * c t := by
              exact sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)
  calc
    inv_sN * sumN N (fun j => Phi s j * (inv_sN * sumN S (fun t => Phi t j * c t)))
        = inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * c t))) := by
            rw [hA, sumN_scale_l N inv_sN (fun j => Phi s j * sumN S (fun t => Phi t j * c t))]
    _ = inv_sN * (inv_sN * sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t)))) := by
            rw [hB]
    _ = inv_sN * (inv_sN * sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))) := by
            rw [hC]
    _ = inv_sN * (inv_sN * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)) := by
            rw [hD]
    _ = (inv_sN * inv_sN) * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
            ring
    _ = inv_N * sumN S (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t) := by
            rw [h_sq]
    _ = sumN S (fun t => inv_N * ((sumN N (fun j => Phi s j * Phi t j)) * c t)) := by
            rw [← sumN_scale_l S inv_N (fun t => (sumN N (fun j => Phi s j * Phi t j)) * c t)]
    _ = sumN S (fun t => (inv_N * sumN N (fun j => Phi s j * Phi t j)) * c t) := by
            apply sumN_ext
            intro t ht
            ring

theorem v0056_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM inv_N inv_M gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X4 Xhat4 : Param4)
    (Phi Psi : Mat)
    (h_sq_phi : inv_sN * inv_sN = inv_N)
    (h_sq_psi : inv_sM * inv_sM = inv_M) :
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R
        (Step07_toParam3 X4) (Step07_toParam3 Xhat4)
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -B_r * (LUwd * r_wD N KB inv_sN gamma w_R
            (Step07_toParam3 X4).p_w (Step07_toParam3 Xhat4).p_w +
          LUwt * r_wtau N M KB inv_sM
            (Step07_toParam3 Xhat4).p_w (Step07_toParam3 X4).p_pi (Step07_toParam3 X4).p_mu +
          LUpd * r_piD N M KB inv_sN gamma w_R
            (Step07_toParam3 X4).p_w (Step07_toParam3 Xhat4).p_pi +
          LUpt * r_pitau M KB inv_sM
            (Step07_toParam3 X4).p_pi (Step07_toParam3 X4).p_mu (Step07_toParam3 Xhat4).p_pi +
          LUmd * r_muD N M KB inv_sN gamma w_R
            (Step07_toParam3 X4).p_w (Step07_toParam3 Xhat4).p_mu +
          LUmt * r_mutau M KB inv_sM
            (Step07_toParam3 X4).p_pi (Step07_toParam3 X4).p_mu (Step07_toParam3 Xhat4).p_mu) -
      (1 / 2) * (
          kw ^ 2 * Qww * blin N N KB.mat_pp
            (Step07_toParam3 Xhat4).p_w (Step07_toParam3 Xhat4).p_w +
          kpi ^ 2 * Qpp * blin M M KB.mat_ss
            (Step07_toParam3 Xhat4).p_pi (Step07_toParam3 Xhat4).p_pi +
          kmu ^ 2 * Qmm * blin M M KB.mat_ss
            (Step07_toParam3 Xhat4).p_mu (Step07_toParam3 Xhat4).p_mu +
          2 * kw * kpi * Qwp * blin N M KB.mat_ppsi
            (Step07_toParam3 Xhat4).p_w (Step07_toParam3 Xhat4).p_pi +
          2 * kw * kmu * Qwm * blin N M KB.mat_ppsi
            (Step07_toParam3 Xhat4).p_w (Step07_toParam3 Xhat4).p_mu +
          2 * kpi * kmu * Qpm * blin M M KB.mat_ss
            (Step07_toParam3 Xhat4).p_pi (Step07_toParam3 Xhat4).p_mu) ∧
    (∀ s, Step07_projected N S inv_sN Phi X4.p4_w s =
      sumN S (fun t => gram_from_Phi N inv_N Phi s t * X4.p4_w t)) ∧
    (∀ s, Step07_projected M S inv_sM Psi X4.p4_aux s =
      sumN S (fun t => gram_from_Phi M inv_M Psi s t * X4.p4_aux t)) := by
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R
    (Step07_toParam3 X4) (Step07_toParam3 Xhat4)
  dsimp only at h16
  refine ⟨h16.1, h16.2.1, h16.2.2, ?_, ?_⟩
  · intro s
    exact Step07_projected_eq_gram N S inv_sN inv_N Phi X4.p4_w h_sq_phi s
  · intro s
    exact Step07_projected_eq_gram M S inv_sM inv_M Psi X4.p4_aux h_sq_psi s

end V0056Cert

end
