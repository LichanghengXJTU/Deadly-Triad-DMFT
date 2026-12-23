import DMFTFoundations

noncomputable section

namespace V0219Cert

open DMFTFoundations

def step07_PhiT_apply (S : ℕ) (alpha : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => alpha * sumN S (fun t => Phi t j * c t)

def step07_Phi_apply (N : ℕ) (alpha : ℝ) (Phi : Mat) (w : Vec) : Vec :=
  fun s => alpha * sumN N (fun j => Phi s j * w j)

theorem step07_kernel_span_identity
    (S N : ℕ) (alpha : ℝ) (Phi : Mat) (c : Vec) (s : ℕ) :
    step07_Phi_apply N alpha Phi (step07_PhiT_apply S alpha Phi c) s =
      sumN S (fun t => gram_from_Phi N (alpha ^ 2) Phi s t * c t) := by
  unfold step07_Phi_apply step07_PhiT_apply gram_from_Phi
  have h_inner :
      (fun j => Phi s j * (alpha * sumN S (fun t => Phi t j * c t))) =
      (fun j => alpha * sumN S (fun t => Phi s j * (Phi t j * c t))) := by
    funext j
    calc
      Phi s j * (alpha * sumN S (fun t => Phi t j * c t))
          = alpha * (Phi s j * sumN S (fun t => Phi t j * c t)) := by ring
      _ = alpha * sumN S (fun t => Phi s j * (Phi t j * c t)) := by
            rw [sumN_scale_l S (Phi s j) (fun t => Phi t j * c t)]
  rw [h_inner]
  rw [sumN_scale_l N alpha (fun j => sumN S (fun t => Phi s j * (Phi t j * c t)))]
  rw [sumN_comm N S (fun j t => Phi s j * (Phi t j * c t))]
  have h_N (t : ℕ) :
      sumN N (fun j => Phi s j * (Phi t j * c t)) =
        sumN N (fun j => Phi s j * Phi t j) * c t := by
    calc
      sumN N (fun j => Phi s j * (Phi t j * c t))
          = sumN N (fun j => (Phi s j * Phi t j) * c t) := by
              apply sumN_ext
              intro j hj
              ring
      _ = sumN N (fun j => Phi s j * Phi t j) * c t := by
              exact sumN_scale_r N (c t) (fun j => Phi s j * Phi t j)
  have hSsum :
      sumN S (fun t => sumN N (fun j => Phi s j * (Phi t j * c t))) =
      sumN S (fun t => sumN N (fun j => Phi s j * Phi t j) * c t) := by
    apply sumN_ext
    intro t ht
    exact h_N t
  rw [hSsum]
  have hR :
      sumN S (fun t => (alpha ^ 2 * sumN N (fun j => Phi s j * Phi t j)) * c t) =
      alpha ^ 2 * sumN S (fun t => sumN N (fun j => Phi s j * Phi t j) * c t) := by
    calc
      sumN S (fun t => (alpha ^ 2 * sumN N (fun j => Phi s j * Phi t j)) * c t)
          = sumN S (fun t => alpha ^ 2 * (sumN N (fun j => Phi s j * Phi t j) * c t)) := by
              apply sumN_ext
              intro t ht
              ring
      _ = alpha ^ 2 * sumN S (fun t => sumN N (fun j => Phi s j * Phi t j) * c t) := by
              exact sumN_scale_l S (alpha ^ 2)
                (fun t => sumN N (fun j => Phi s j * Phi t j) * c t)
  rw [hR]
  ring

theorem v0219_step07_causal_saddle_reduction
    (N M S : ℕ) (alpha : ℝ) (Phi : Mat) (c : Vec)
    (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3) :
    (∀ s, step07_Phi_apply N alpha Phi (step07_PhiT_apply S alpha Phi c) s =
        sumN S (fun t => gram_from_Phi N (alpha ^ 2) Phi s t * c t)) ∧
    (let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
     let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
     S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
        -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
     S_collective_pair B_r OP0 L0 = 0 ∧
     S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
        -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w +
                LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu +
                LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi +
                LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi +
                LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu +
                LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu) -
        (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w +
                   kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi +
                   kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu +
                   2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi +
                   2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu +
                   2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)) := by
  constructor
  · intro s
    exact step07_kernel_span_identity S N alpha Phi c s
  · exact eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat

end V0219Cert

end
