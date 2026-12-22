import DMFTFoundations

noncomputable section

namespace V0063Cert

open DMFTFoundations

def Step07_embedW (_N S : ℕ) (inv_sN : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_sN * sumN S (fun s => Phi s j * c s)

def Step07_readW (N S : ℕ) (inv_sN : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun t => inv_sN * sumN N (fun j => Phi t j * Step07_embedW N S inv_sN Phi c j)

def Step07_gramShift (N : ℕ) (inv_sN : ℝ) (Phi : Mat) : Mat :=
  gram_from_Phi N (inv_sN * inv_sN) Phi

def Step07_matVec (S : ℕ) (K : Mat) (c : Vec) : Vec :=
  fun t => sumN S (fun s => K t s * c s)

theorem v0063_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi : Mat) (cW : Vec) :
    (S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
     S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
     S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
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
    (∀ t : ℕ,
      Step07_readW N S inv_sN Phi cW t =
        Step07_matVec S (Step07_gramShift N inv_sN Phi) cW t) := by
  constructor
  · exact eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
      LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  · intro t
    unfold Step07_readW Step07_embedW Step07_matVec Step07_gramShift gram_from_Phi
    let Afun : ℕ → ℝ := fun j =>
      Phi t j * sumN S (fun s => Phi s j * cW s)
    have hL1 :
        sumN N (fun j =>
            Phi t j * (inv_sN * sumN S (fun s => Phi s j * cW s))) =
          sumN N (fun j => inv_sN * Afun j) := by
      apply sumN_ext
      intro j hj
      dsimp only [Afun]
      ring
    have hL :
        inv_sN * sumN N (fun j =>
            Phi t j * (inv_sN * sumN S (fun s => Phi s j * cW s))) =
          (inv_sN * inv_sN) * sumN N Afun := by
      rw [hL1, sumN_scale_l N inv_sN Afun]
      ring
    have hitem : ∀ j : ℕ,
        Afun j =
          sumN S (fun s => (Phi t j * Phi s j) * cW s) := by
      intro j
      dsimp only [Afun]
      calc
        Phi t j * sumN S (fun s => Phi s j * cW s)
            = sumN S (fun s => Phi t j * (Phi s j * cW s)) := by
              exact (sumN_scale_l S (Phi t j)
                (fun s => Phi s j * cW s)).symm
        _ = sumN S (fun s => (Phi t j * Phi s j) * cW s) := by
              apply sumN_ext
              intro s hs
              ring
    have hA1 :
        sumN N Afun =
          sumN N (fun j =>
            sumN S (fun s => (Phi t j * Phi s j) * cW s)) := by
      apply sumN_ext
      intro j hj
      exact hitem j
    have hA2 :
        sumN N (fun j =>
            sumN S (fun s => (Phi t j * Phi s j) * cW s)) =
          sumN S (fun s =>
            sumN N (fun j => (Phi t j * Phi s j) * cW s)) := by
      exact sumN_comm N S
        (fun j s => (Phi t j * Phi s j) * cW s)
    have hA3 :
        sumN S (fun s =>
            sumN N (fun j => (Phi t j * Phi s j) * cW s)) =
          sumN S (fun s =>
            sumN N (fun j => Phi t j * Phi s j) * cW s) := by
      apply sumN_ext
      intro s hs
      exact sumN_scale_r N (cW s)
        (fun j => Phi t j * Phi s j)
    have hA :
        sumN N Afun =
          sumN S (fun s =>
            sumN N (fun j => Phi t j * Phi s j) * cW s) :=
      (hA1.trans hA2).trans hA3
    have hR :
        sumN S (fun s =>
            (inv_sN * inv_sN *
                sumN N (fun j => Phi t j * Phi s j)) * cW s) =
          (inv_sN * inv_sN) *
            sumN S (fun s =>
              sumN N (fun j => Phi t j * Phi s j) * cW s) := by
      calc
        sumN S (fun s =>
            (inv_sN * inv_sN *
                sumN N (fun j => Phi t j * Phi s j)) * cW s)
            = sumN S (fun s =>
                (inv_sN * inv_sN) *
                  (sumN N (fun j => Phi t j * Phi s j) * cW s)) := by
              apply sumN_ext
              intro s hs
              ring
        _ = (inv_sN * inv_sN) *
              sumN S (fun s =>
                sumN N (fun j => Phi t j * Phi s j) * cW s) := by
              exact sumN_scale_l S (inv_sN * inv_sN)
                (fun s =>
                  sumN N (fun j => Phi t j * Phi s j) * cW s)
    calc
      inv_sN * sumN N (fun j =>
          Phi t j * (inv_sN * sumN S (fun s => Phi s j * cW s)))
          = (inv_sN * inv_sN) * sumN N Afun := hL
      _ = (inv_sN * inv_sN) *
            sumN S (fun s =>
              sumN N (fun j => Phi t j * Phi s j) * cW s) := by
            rw [hA]
      _ = sumN S (fun s =>
            (inv_sN * inv_sN *
                sumN N (fun j => Phi t j * Phi s j)) * cW s) := hR.symm

end V0063Cert
