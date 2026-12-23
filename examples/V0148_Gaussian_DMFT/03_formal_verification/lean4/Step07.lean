import DMFTFoundations

noncomputable section

namespace V0148Cert

open DMFTFoundations

theorem v0148_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (c : Vec) (hNpos : 0 < N) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
        -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
      S_collective_pair B_r OP0 L0 = 0 ∧
      S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
        -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w + LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu +
            LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi + LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi +
            LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu + LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu) -
        (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w + kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi +
                   kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu + 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi +
                   2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu + 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)) ∧
    (∀ s : ℕ,
      (1 / Real.sqrt (N : ℝ)) *
          sumN N (fun j => Phi s j *
            ((1 / Real.sqrt (N : ℝ)) * sumN S (fun t => Phi t j * c t)))
        =
        sumN S (fun t =>
          gram_from_Phi N (1 / (N : ℝ)) Phi s t * c t)) := by
  refine ⟨?_, ?_⟩
  · exact eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  · intro s
    let q : ℝ := 1 / Real.sqrt (N : ℝ)
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNposR
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNposR
    have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hNposR
    have hsqrt_sq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt hN0
    have hq2 : q * q = 1 / (N : ℝ) := by
      dsimp [q]
      field_simp [hsqrt_ne, hNne] <;> nlinarith [hsqrt_sq]
    have hsummand : ∀ j, j < N →
        Phi s j * (q * sumN S (fun t => Phi t j * c t))
          = q * sumN S (fun t => Phi s j * (Phi t j * c t)) := by
      intro j hj
      calc
        Phi s j * (q * sumN S (fun t => Phi t j * c t))
            = q * (Phi s j * sumN S (fun t => Phi t j * c t)) := by ring
        _ = q * sumN S (fun t => Phi s j * (Phi t j * c t)) := by
              rw [sumN_scale_l S (Phi s j) (fun t => Phi t j * c t)]
    have h1 :
        sumN N (fun j => Phi s j * (q * sumN S (fun t => Phi t j * c t)))
          = q * sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t))) := by
      calc
        sumN N (fun j => Phi s j * (q * sumN S (fun t => Phi t j * c t)))
            = sumN N (fun j => q * sumN S (fun t => Phi s j * (Phi t j * c t))) := by
                apply sumN_ext N
                intro j hj
                exact hsummand j hj
        _ = q * sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t))) :=
                sumN_scale_l N q (fun j => sumN S (fun t => Phi s j * (Phi t j * c t)))
    have hAt : ∀ t, t < S →
        (sumN N (fun j => Phi s j * Phi t j)) * c t
          = sumN N (fun j => Phi s j * (Phi t j * c t)) := by
      intro t ht
      calc
        (sumN N (fun j => Phi s j * Phi t j)) * c t
            = sumN N (fun j => (Phi s j * Phi t j) * c t) :=
                (sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)).symm
        _ = sumN N (fun j => Phi s j * (Phi t j * c t)) := by
                apply sumN_ext N
                intro j hj
                ring
    have hsummand_t : ∀ t, t < S →
        gram_from_Phi N (1 / (N : ℝ)) Phi s t * c t
          = (1 / (N : ℝ)) * sumN N (fun j => Phi s j * (Phi t j * c t)) := by
      intro t ht
      dsimp [gram_from_Phi]
      calc
        ((1 / (N : ℝ)) * sumN N (fun j => Phi s j * Phi t j)) * c t
            = (1 / (N : ℝ)) * ((sumN N (fun j => Phi s j * Phi t j)) * c t) := by ring
        _ = (1 / (N : ℝ)) * sumN N (fun j => Phi s j * (Phi t j * c t)) := by
              rw [hAt t ht]
    have hR :
        sumN S (fun t => gram_from_Phi N (1 / (N : ℝ)) Phi s t * c t)
          = (1 / (N : ℝ)) * sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) := by
      calc
        sumN S (fun t => gram_from_Phi N (1 / (N : ℝ)) Phi s t * c t)
            = sumN S (fun t => (1 / (N : ℝ)) * sumN N (fun j => Phi s j * (Phi t j * c t))) := by
                apply sumN_ext S
                intro t ht
                exact hsummand_t t ht
        _ = (1 / (N : ℝ)) * sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) :=
                sumN_scale_l S (1 / (N : ℝ)) (fun t => sumN N (fun j => Phi s j * (Phi t j * c t)))
    change q * sumN N (fun j => Phi s j * (q * sumN S (fun t => Phi t j * c t))) =
      sumN S (fun t => gram_from_Phi N (1 / (N : ℝ)) Phi s t * c t)
    calc
      q * sumN N (fun j => Phi s j * (q * sumN S (fun t => Phi t j * c t)))
          = q * (q * sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t)))) := by
              rw [h1]
      _ = (q * q) * sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t))) := by
              ring
      _ = (1 / (N : ℝ)) * sumN N (fun j => sumN S (fun t => Phi s j * (Phi t j * c t))) := by
              rw [hq2]
      _ = (1 / (N : ℝ)) * sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) := by
              rw [sumN_comm N S (fun j t => Phi s j * (Phi t j * c t))]
      _ = sumN S (fun t => gram_from_Phi N (1 / (N : ℝ)) Phi s t * c t) := hR.symm

end V0148Cert
