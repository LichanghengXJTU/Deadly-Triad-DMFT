import DMFTFoundations

noncomputable section

namespace V0081Cert

open DMFTFoundations

theorem v0081_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param4)
    (inv_N inv_M aPhi aPsi : ℝ) (Phi Psi : Mat)
    (c_w c_pi c_eta : Vec)
    (hPhi : inv_N = aPhi * aPhi) (hPsi : inv_M = aPsi * aPsi) :
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) ∧
    (S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) ∧
    (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R
        (Param3.mk X.p4_w X.p4_pi X.p4_mu)
        (Param3.mk Xhat.p4_w Xhat.p4_pi Xhat.p4_mu)
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -B_r * (LUwd * r_wD N KB inv_sN gamma w_R X.p4_w Xhat.p4_w +
              LUwt * r_wtau N M KB inv_sM Xhat.p4_w X.p4_pi X.p4_mu +
              LUpd * r_piD N M KB inv_sN gamma w_R X.p4_w Xhat.p4_pi +
              LUpt * r_pitau M KB inv_sM X.p4_pi X.p4_mu Xhat.p4_pi +
              LUmd * r_muD N M KB inv_sN gamma w_R X.p4_w Xhat.p4_mu +
              LUmt * r_mutau M KB inv_sM X.p4_pi X.p4_mu Xhat.p4_mu) -
      (1 / 2) * (kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p4_w Xhat.p4_w +
                 kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p4_pi Xhat.p4_pi +
                 kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p4_mu Xhat.p4_mu +
                 2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p4_w Xhat.p4_pi +
                 2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p4_w Xhat.p4_mu +
                 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p4_pi Xhat.p4_mu)) ∧
    (∀ s : ℕ,
      aPhi * sumN N (fun j => Phi s j * (aPhi * sumN S (fun t => Phi t j * c_w t))) =
        sumN S (fun t => gram_from_Phi N inv_N Phi s t * c_w t)) ∧
    (∀ s : ℕ,
      aPsi * sumN M (fun j => Psi s j * (aPsi * sumN S (fun t => Psi t j * c_pi t))) =
        sumN S (fun t => gram_from_Phi M inv_M Psi s t * c_pi t)) ∧
    (∀ s : ℕ,
      aPsi * sumN M (fun j => Psi s j * (aPsi * sumN S (fun t => Psi t j * c_eta t))) =
        sumN S (fun t => gram_from_Phi M inv_M Psi s t * c_eta t)) := by
  have h := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R
    (Param3.mk X.p4_w X.p4_pi X.p4_mu)
    (Param3.mk Xhat.p4_w Xhat.p4_pi Xhat.p4_mu)
  dsimp only at h
  have hproj :
      ∀ (L : ℕ) (a inv : ℝ) (A : Mat) (c : Vec), inv = a * a →
        ∀ s : ℕ,
          a * sumN L (fun j => A s j * (a * sumN S (fun t => A t j * c t))) =
            sumN S (fun t => gram_from_Phi L inv A s t * c t) := by
    intro L a inv A c hA s
    dsimp only [gram_from_Phi]
    rw [hA]
    calc
      a * sumN L (fun j => A s j * (a * sumN S (fun t => A t j * c t)))
        = sumN L (fun j => a * (A s j * (a * sumN S (fun t => A t j * c t)))) := by
          exact (sumN_scale_l L a
            (fun j => A s j * (a * sumN S (fun t => A t j * c t)))).symm
      _ = sumN L (fun j => sumN S (fun t => (a * a) * (A s j * A t j) * c t)) := by
        apply sumN_ext
        intro j hj
        have h1 : sumN S (fun t => (a * a) * (A s j * A t j) * c t)
            = ((a * a) * A s j) * sumN S (fun t => A t j * c t) := by
          have h2 : (fun t => (a * a) * (A s j * A t j) * c t)
              = (fun t => ((a * a) * A s j) * (A t j * c t)) := by
            funext t
            ring
          rw [h2, sumN_scale_l]
        rw [h1]
        ring
      _ = sumN S (fun t => sumN L (fun j => (a * a) * (A s j * A t j) * c t)) := by
        exact sumN_comm L S (fun j t => (a * a) * (A s j * A t j) * c t)
      _ = sumN S (fun t => (a * a * sumN L (fun j => A s j * A t j)) * c t) := by
        apply sumN_ext
        intro t ht
        have h1 : sumN L (fun j => (a * a) * (A s j * A t j) * c t)
            = ((a * a) * c t) * sumN L (fun j => A s j * A t j) := by
          have h2 : (fun j => (a * a) * (A s j * A t j) * c t)
              = (fun j => ((a * a) * c t) * (A s j * A t j)) := by
            funext j
            ring
          rw [h2, sumN_scale_l]
        rw [h1]
        ring
  refine ⟨h.1, h.2.1, h.2.2, ?_, ?_, ?_⟩
  · intro s
    exact hproj N aPhi inv_N Phi c_w hPhi s
  · intro s
    exact hproj M aPsi inv_M Psi c_pi hPsi s
  · intro s
    exact hproj M aPsi inv_M Psi c_eta hPsi s

end V0081Cert
