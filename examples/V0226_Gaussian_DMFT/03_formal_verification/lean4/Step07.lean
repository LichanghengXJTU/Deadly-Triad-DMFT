import DMFTFoundations
noncomputable section
namespace V0226Cert
open DMFTFoundations

def Step07_MatVec (S : ℕ) (K : Mat) (c : Vec) : Vec :=
  fun s => sumN S (fun t => K s t * c t)

def Step07_GateauxStationarity
    (B_r Hc Hh Uc Uh Qc Qh : ℝ) : Prop :=
  ∀ dH dU dQ : ℝ,
    (B_r / 2) * (Hc - Hh) * dH +
    B_r * (Uc - Uh) * dU +
    (B_r / 2) * (Qc - Qh) * dQ = 0

def Step07_KernelSpanReduction
    (S N M : ℕ) (inv_N inv_M b_pi b_mu : ℝ)
    (Phi Psi : Mat) (cwv cpiv cmuv : Vec) : Prop :=
  (∀ s : ℕ,
    Step07_MatVec S (gram_from_Phi N inv_N Phi) cwv s =
      inv_N * sumN N (fun j => Phi s j * sumN S (fun t => Phi t j * cwv t))) ∧
  (∀ s : ℕ,
    b_pi + Step07_MatVec S (gram_from_Phi M inv_M Psi) cpiv s =
      b_pi + inv_M * sumN M (fun j => Psi s j * sumN S (fun t => Psi t j * cpiv t))) ∧
  (∀ s : ℕ,
    b_mu + Step07_MatVec S (gram_from_Phi M inv_M Psi) cmuv s =
      b_mu + inv_M * sumN M (fun j => Psi s j * sumN S (fun t => Psi t j * cmuv t)))

theorem v0226_step07_causal_saddle_reduction
    (N M S : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (Hcoll Hhat Ucoll Uhat Qcoll Qhat : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3)
    (inv_N inv_M b_pi b_mu : ℝ) (Phi Psi : Mat)
    (cw_vec cpi_vec cmu_vec : Vec)
    (hB : B_r ≠ 0)
    (hstat : Step07_GateauxStationarity B_r Hcoll Hhat Ucoll Uhat Qcoll Qhat) :
    (Hcoll = Hhat ∧ Ucoll = Uhat ∧ Qcoll = Qhat) ∧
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
                     2 * kpi * kmu * Qpm * blin M M KB.mat_ss Xhat.p_pi Xhat.p_mu) ∧
    Step07_KernelSpanReduction S N M inv_N inv_M b_pi b_mu Phi Psi cw_vec cpi_vec cmu_vec := by
  have hsaddle : Hcoll = Hhat ∧ Ucoll = Uhat ∧ Qcoll = Qhat := by
    have hHraw : (B_r / 2) * (Hcoll - Hhat) = 0 := by
      have h := hstat 1 0 0
      simpa using h
    have hUraw : B_r * (Ucoll - Uhat) = 0 := by
      have h := hstat 0 1 0
      simpa using h
    have hQraw : (B_r / 2) * (Qcoll - Qhat) = 0 := by
      have h := hstat 0 0 1
      simpa using h
    have hBhalf : B_r / 2 ≠ 0 := by
      intro hz
      apply hB
      linarith
    refine ⟨?_, ?_, ?_⟩
    · have hz : Hcoll - Hhat = 0 := (mul_eq_zero.mp hHraw).resolve_left hBhalf
      linarith
    · have hz : Ucoll - Uhat = 0 := (mul_eq_zero.mp hUraw).resolve_left hB
      linarith
    · have hz : Qcoll - Qhat = 0 := (mul_eq_zero.mp hQraw).resolve_left hBhalf
      linarith
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
  dsimp only at h16
  rcases h16 with ⟨hTraj, hPair, hAC⟩
  have kernel_matvec :
      ∀ (D : ℕ) (invD : ℝ) (A : Mat) (v : Vec) (s : ℕ),
        Step07_MatVec S (gram_from_Phi D invD A) v s =
          invD * sumN D (fun j => A s j * sumN S (fun t => A t j * v t)) := by
    intro D invD A v s
    unfold Step07_MatVec
    have hswap :
        sumN S (fun t => sumN D (fun j => A s j * A t j) * v t) =
          sumN D (fun j => sumN S (fun t => (A s j * A t j) * v t)) := by
      calc
        sumN S (fun t => sumN D (fun j => A s j * A t j) * v t)
            = sumN S (fun t => sumN D (fun j => (A s j * A t j) * v t)) := by
              apply sumN_ext
              intro t ht
              rw [← sumN_scale_r D (v t) (fun j => A s j * A t j)]
        _ = sumN D (fun j => sumN S (fun t => (A s j * A t j) * v t)) := by
              exact sumN_comm S D (fun t j => (A s j * A t j) * v t)
    have hfactor :
        sumN D (fun j => sumN S (fun t => (A s j * A t j) * v t)) =
          sumN D (fun j => A s j * sumN S (fun t => A t j * v t)) := by
      apply sumN_ext
      intro j hj
      calc
        sumN S (fun t => (A s j * A t j) * v t)
            = sumN S (fun t => A s j * (A t j * v t)) := by
              apply sumN_ext
              intro t ht
              ring
        _ = A s j * sumN S (fun t => A t j * v t) := by
              exact sumN_scale_l S (A s j) (fun t => A t j * v t)
    calc
      sumN S (fun t => gram_from_Phi D invD A s t * v t)
          = sumN S (fun t => invD * (sumN D (fun j => A s j * A t j) * v t)) := by
            apply sumN_ext
            intro t ht
            dsimp [gram_from_Phi]
            ring
      _ = invD * sumN S (fun t => sumN D (fun j => A s j * A t j) * v t) := by
            exact sumN_scale_l S invD (fun t => sumN D (fun j => A s j * A t j) * v t)
      _ = invD * sumN D (fun j => sumN S (fun t => (A s j * A t j) * v t)) := by
            rw [hswap]
      _ = invD * sumN D (fun j => A s j * sumN S (fun t => A t j * v t)) := by
            rw [hfactor]
  have hKernel :
      Step07_KernelSpanReduction S N M inv_N inv_M b_pi b_mu Phi Psi cw_vec cpi_vec cmu_vec := by
    refine ⟨?_, ?_, ?_⟩
    · exact kernel_matvec N inv_N Phi cw_vec
    · intro s
      rw [kernel_matvec M inv_M Psi cpi_vec s]
    · intro s
      rw [kernel_matvec M inv_M Psi cmu_vec s]
  exact ⟨hsaddle, hTraj, hPair, hAC, hKernel⟩

end V0226Cert
