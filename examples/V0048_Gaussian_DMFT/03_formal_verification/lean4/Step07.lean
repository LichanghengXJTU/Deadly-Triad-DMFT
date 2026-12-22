import DMFTFoundations

noncomputable section

namespace V0048Cert

open DMFTFoundations

theorem v0048_step07_causal_saddle_reduction
    (N M Sdim : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (Phi Psi : Mat) (c_w_vec c_pi_vec : Vec) :
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
        -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 ∧
    S_AC_exponent N M KB B_r inv_sN inv_sM gamma kw kpi kmu w_R X Xhat
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -B_r * (
        LUwd * r_wD N KB inv_sN gamma w_R X.p_w Xhat.p_w +
        LUwt * r_wtau N M KB inv_sM Xhat.p_w X.p_pi X.p_mu +
        LUpd * r_piD N M KB inv_sN gamma w_R X.p_w Xhat.p_pi +
        LUpt * r_pitau M KB inv_sM X.p_pi X.p_mu Xhat.p_pi +
        LUmd * r_muD N M KB inv_sN gamma w_R X.p_w Xhat.p_mu +
        LUmt * r_mutau M KB inv_sM X.p_pi X.p_mu Xhat.p_mu) -
      (1 / 2) * (
        kw ^ 2 * Qww * blin N N KB.mat_pp Xhat.p_w Xhat.p_w +
        kpi ^ 2 * Qpp * blin M M KB.mat_ss Xhat.p_pi Xhat.p_pi +
        kmu ^ 2 * Qmm * blin M M KB.mat_ss Xhat.p_mu Xhat.p_mu +
        2 * kw * kpi * Qwp * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_pi +
        2 * kw * kmu * Qwm * blin N M KB.mat_ppsi Xhat.p_w Xhat.p_mu +
        2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) ∧
    (∀ s : ℕ,
      inv_sN * sumN N (fun j => Phi s j *
        (inv_sN * sumN Sdim (fun t => Phi t j * c_w_vec t))) =
      sumN Sdim (fun t =>
        gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w_vec t)) ∧
    (∀ s : ℕ,
      inv_sM * sumN M (fun j => Psi s j *
        (inv_sM * sumN Sdim (fun t => Psi t j * c_pi_vec t))) =
      sumN Sdim (fun t =>
        gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_pi_vec t)) := by
  have kernel_proj :
      ∀ (D Sdim : ℕ) (a : ℝ) (P : Mat) (c : Vec) (s : ℕ),
        a * sumN D (fun j => P s j *
          (a * sumN Sdim (fun t => P t j * c t))) =
        sumN Sdim (fun t =>
          gram_from_Phi D (a * a) P s t * c t) := by
    intro D Sdim a P c s
    have hstep1 :
        (fun j : ℕ => P s j *
          (a * sumN Sdim (fun t => P t j * c t))) =
        (fun j : ℕ =>
          a * sumN Sdim (fun t => P s j * (P t j * c t))) := by
      funext j
      rw [sumN_scale_l Sdim (P s j) (fun t => P t j * c t)]
      ring
    have hterm :
        ∀ t : ℕ,
          (a * a * sumN D (fun j => P s j * P t j)) * c t =
          (a * a) * sumN D (fun j => P s j * (P t j * c t)) := by
      intro t
      calc
        (a * a * sumN D (fun j => P s j * P t j)) * c t
            = (a * a) * (sumN D (fun j => P s j * P t j) * c t) := by
                ring
        _ = (a * a) * sumN D (fun j => (P s j * P t j) * c t) := by
                rw [← sumN_scale_r D (c t) (fun j => P s j * P t j)]
        _ = (a * a) * sumN D (fun j => P s j * (P t j * c t)) := by
                apply congrArg (fun z : ℝ => (a * a) * z)
                apply sumN_ext D
                intro j hj
                ring
    have hR :
        sumN Sdim (fun t => gram_from_Phi D (a * a) P s t * c t) =
        (a * a) * sumN Sdim (fun t =>
          sumN D (fun j => P s j * (P t j * c t))) := by
      calc
        sumN Sdim (fun t => gram_from_Phi D (a * a) P s t * c t)
            = sumN Sdim (fun t =>
                (a * a) * sumN D (fun j => P s j * (P t j * c t))) := by
                apply sumN_ext Sdim
                intro t ht
                dsimp only [gram_from_Phi]
                exact hterm t
        _ = (a * a) * sumN Sdim (fun t =>
              sumN D (fun j => P s j * (P t j * c t))) := by
                rw [sumN_scale_l Sdim (a * a)
                  (fun t => sumN D (fun j => P s j * (P t j * c t)))]
    calc
      a * sumN D (fun j => P s j *
          (a * sumN Sdim (fun t => P t j * c t)))
          = a * sumN D (fun j =>
              a * sumN Sdim (fun t => P s j * (P t j * c t))) := by
                rw [hstep1]
      _ = a * (a * sumN D (fun j =>
              sumN Sdim (fun t => P s j * (P t j * c t)))) := by
                rw [sumN_scale_l D a
                  (fun j => sumN Sdim
                    (fun t => P s j * (P t j * c t)))]
      _ = a * (a * sumN Sdim (fun t =>
              sumN D (fun j => P s j * (P t j * c t)))) := by
                rw [sumN_comm D Sdim
                  (fun j t => P s j * (P t j * c t))]
      _ = (a * a) * sumN Sdim (fun t =>
              sumN D (fun j => P s j * (P t j * c t))) := by
                ring
      _ = sumN Sdim (fun t =>
              gram_from_Phi D (a * a) P s t * c t) := hR.symm

  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu
    yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  have hPhi :
      ∀ s : ℕ,
        inv_sN * sumN N (fun j => Phi s j *
          (inv_sN * sumN Sdim (fun t => Phi t j * c_w_vec t))) =
        sumN Sdim (fun t =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s t * c_w_vec t) :=
    fun s => kernel_proj N Sdim inv_sN Phi c_w_vec s
  have hPsi :
      ∀ s : ℕ,
        inv_sM * sumN M (fun j => Psi s j *
          (inv_sM * sumN Sdim (fun t => Psi t j * c_pi_vec t))) =
        sumN Sdim (fun t =>
          gram_from_Phi M (inv_sM * inv_sM) Psi s t * c_pi_vec t) :=
    fun s => kernel_proj M Sdim inv_sM Psi c_pi_vec s
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h16.1
  · exact h16.2.1
  · exact h16.2.2
  · exact hPhi
  · exact hPsi

end V0048Cert
