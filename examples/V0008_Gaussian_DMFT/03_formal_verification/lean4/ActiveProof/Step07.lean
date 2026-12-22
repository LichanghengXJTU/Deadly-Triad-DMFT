import DMFTFoundations

noncomputable section

namespace V0008Cert

open DMFTFoundations

theorem v0008_step07_causal_saddle_reduction
    (N M Sdim : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (cW cPsi cEta : Vec)
    (inv_N inv_M : ℝ)
    (hInvN : inv_N = inv_sN * inv_sN)
    (hInvM : inv_M = inv_sM * inv_sM) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu OP0 L0 =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt)) ∧
    S_collective_pair B_r OP0 L0 = 0 ∧
    (S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat OP0 L0 =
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
                 2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu)) ∧
    (∀ s : ℕ,
      inv_sN * sumN N
          (fun j => Phi s j * (inv_sN * sumN Sdim (fun t => Phi t j * cW t))) =
        sumN Sdim (fun t => gram_from_Phi N inv_N Phi s t * cW t)) ∧
    (∀ s : ℕ,
      inv_sM * sumN M
          (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cPsi t))) =
        sumN Sdim (fun t => gram_from_Phi M inv_M Psi s t * cPsi t)) ∧
    (∀ s : ℕ,
      inv_sM * sumN M
          (fun j => Psi s j * (inv_sM * sumN Sdim (fun t => Psi t j * cEta t))) =
        sumN Sdim (fun t => gram_from_Phi M inv_M Psi s t * cEta t)) := by
  dsimp only
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  have span_proj :
      ∀ (D R : ℕ) (invD inv_sD : ℝ) (Mtx : Mat) (c : Vec),
        invD = inv_sD * inv_sD →
        ∀ s : ℕ,
          inv_sD * sumN D
              (fun j => Mtx s j * (inv_sD * sumN R (fun t => Mtx t j * c t))) =
            sumN R (fun t => gram_from_Phi D invD Mtx s t * c t) := by
    intro D R invD inv_sD Mtx c hInv s
    unfold gram_from_Phi
    have hOuter :
        inv_sD * sumN D
            (fun j => Mtx s j * (inv_sD * sumN R (fun t => Mtx t j * c t))) =
          inv_sD *
            ((sumN D (fun j => Mtx s j * sumN R (fun t => Mtx t j * c t))) * inv_sD) := by
      congr 1
      have hptSum :
          sumN D (fun j => Mtx s j * (inv_sD * sumN R (fun t => Mtx t j * c t))) =
            sumN D
              (fun j => (Mtx s j * sumN R (fun t => Mtx t j * c t)) * inv_sD) :=
        sumN_ext D _ _ (fun j _ => by ring)
      rw [hptSum, sumN_scale_r]
    have hInner :
        sumN D (fun j => Mtx s j * sumN R (fun t => Mtx t j * c t)) =
          sumN R
            (fun t => (sumN D (fun j => Mtx s j * Mtx t j)) * c t) := by
      have h1 :
          sumN D (fun j => Mtx s j * sumN R (fun t => Mtx t j * c t)) =
            sumN D
              (fun j => sumN R (fun t => Mtx s j * (Mtx t j * c t))) := by
        refine sumN_ext D _ _ ?_
        intro j _
        exact (sumN_scale_l R (Mtx s j) (fun t => Mtx t j * c t)).symm
      rw [h1]
      rw [sumN_comm D R (fun j t => Mtx s j * (Mtx t j * c t))]
      refine sumN_ext R _ _ ?_
      intro t _
      have hptSum :
          sumN D (fun j => Mtx s j * (Mtx t j * c t)) =
            sumN D (fun j => (Mtx s j * Mtx t j) * c t) :=
        sumN_ext D _ _ (fun j _ => by ring)
      rw [hptSum, sumN_scale_r]
    have hScale :
        inv_sD *
            ((sumN D (fun j => Mtx s j * sumN R (fun t => Mtx t j * c t))) * inv_sD) =
          (inv_sD * inv_sD) *
            sumN D (fun j => Mtx s j * sumN R (fun t => Mtx t j * c t)) := by
      ring
    rw [hOuter, hScale, ← hInv, hInner]
    rw [← sumN_scale_l R invD
      (fun t => (sumN D (fun j => Mtx s j * Mtx t j)) * c t)]
    refine sumN_ext R _ _ ?_
    intro t _
    ring
  refine ⟨h16.1, h16.2.1, h16.2.2, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s
    exact span_proj N Sdim inv_N inv_sN Phi cW hInvN s
  · intro s
    exact span_proj M Sdim inv_M inv_sM Psi cPsi hInvM s
  · intro s
    exact span_proj M Sdim inv_M inv_sM Psi cEta hInvM s

end V0008Cert

end
