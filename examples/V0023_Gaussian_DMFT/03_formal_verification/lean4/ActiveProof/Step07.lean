import DMFTFoundations

noncomputable section

namespace V0023Cert

open DMFTFoundations

def step07_Spair (B LH0 dLH Hval LU0 dLU Uval LQ0 dLQ Qval t : ℝ) : ℝ :=
  (B / 2) * (LH0 + t * dLH) * Hval
  + B * (LU0 + t * dLU) * Uval
  + (B / 2) * (LQ0 + t * dLQ) * Qval

def step07_SAC (B LH0 dLH hval LU0 dLU rval LQ0 dLQ Fsq t : ℝ) : ℝ :=
  -((B / 2) * (LH0 + t * dLH) * hval
    + B * (LU0 + t * dLU) * rval
    + (B / 2) * (LQ0 + t * dLQ) * Fsq)

def step07_Straj (B Hval t : ℝ) : ℝ :=
  (B / 2) * t ^ 2 * Hval

def step07_S (B LH0 dLH Hval hval LU0 dLU Uval rval LQ0 dLQ Qval Fsq t : ℝ) : ℝ :=
  step07_Spair B LH0 dLH Hval LU0 dLU Uval LQ0 dLQ Qval t
  + step07_SAC B LH0 dLH hval LU0 dLU rval LQ0 dLQ Fsq t
  + step07_Straj B Hval t

def step07_RHS (B dLH Hval hval dLU Uval rval dLQ Qval Fsq : ℝ) : ℝ :=
  (B / 2) * dLH * (Hval - hval)
  + B * dLU * (Uval - rval)
  + (B / 2) * dLQ * (Qval - Fsq)

def step07_w0 (s phi11 phi21 cw1 cw2 : ℝ) : ℝ :=
  (1 / s) * (phi11 * cw1 + phi21 * cw2)

def step07_w1 (s phi12 phi22 cw1 cw2 : ℝ) : ℝ :=
  (1 / s) * (phi12 * cw1 + phi22 * cw2)

def step07_Vw0 (s phi11 phi12 phi21 phi22 cw1 cw2 : ℝ) : ℝ :=
  (1 / s) * (phi11 * (step07_w0 s phi11 phi21 cw1 cw2) + phi12 * (step07_w1 s phi12 phi22 cw1 cw2))

def step07_Vw1 (s phi11 phi12 phi21 phi22 cw1 cw2 : ℝ) : ℝ :=
  (1 / s) * (phi21 * (step07_w0 s phi11 phi21 cw1 cw2) + phi22 * (step07_w1 s phi12 phi22 cw1 cw2))

def step07_Kphi_c0 (s phi11 phi12 phi21 phi22 cw1 cw2 : ℝ) : ℝ :=
  (1 / (s * s)) * ((phi11 ^ 2 + phi12 ^ 2) * cw1 + (phi11 * phi21 + phi12 * phi22) * cw2)

def step07_Kphi_c1 (s phi11 phi12 phi21 phi22 cw1 cw2 : ℝ) : ℝ :=
  (1 / (s * s)) * ((phi21 * phi11 + phi22 * phi12) * cw1 + (phi21 ^ 2 + phi22 ^ 2) * cw2)

theorem v0023_step07_causal_saddle_reduction
  (N M : ℕ) (KB : KernelBlocks)
  (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
  (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
  (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
  (w_R : Vec) (X Xhat : Param3)
  (B LH0 dLH Hval hval LU0 dLU Uval rval LQ0 dLQ Qval Fsq : ℝ)
  (s phi11 phi12 phi21 phi22 cw1 cw2 : ℝ)
  (hs : s ≠ 0) :
  (∀ t : ℝ,
    step07_S B LH0 dLH Hval hval LU0 dLU Uval rval LQ0 dLQ Qval Fsq t =
      step07_S B LH0 dLH Hval hval LU0 dLU Uval rval LQ0 dLQ Qval Fsq 0
        + t * step07_RHS B dLH Hval hval dLU Uval rval dLQ Qval Fsq
        + t ^ 2 * ((B / 2) * Hval)) ∧
  (step07_Vw0 s phi11 phi12 phi21 phi22 cw1 cw2 =
    step07_Kphi_c0 s phi11 phi12 phi21 phi22 cw1 cw2) ∧
  (step07_Vw1 s phi11 phi12 phi21 phi22 cw1 cw2 =
    step07_Kphi_c1 s phi11 phi12 phi21 phi22 cw1 cw2) ∧
  (S_collective_pair B_r
    (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
    (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    dsimp [step07_S, step07_Spair, step07_SAC, step07_Straj, step07_RHS]
    ring
  · dsimp [step07_Vw0, step07_Kphi_c0, step07_w0, step07_w1]
    have hss : s * s ≠ 0 := mul_ne_zero hs hs
    field_simp [hs, hss]
    ring
  · dsimp [step07_Vw1, step07_Kphi_c1, step07_w0, step07_w1]
    have hss : s * s ≠ 0 := mul_ne_zero hs hs
    field_simp [hs, hss]
    ring
  · have h := eq16_causal_saddle_traj_and_susceptibility_reduction
      N M KB B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu
      Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm LUwd LUwt LUpd LUpt LUmd LUmt w_R X Xhat
    dsimp only at h
    exact h.2.1

end V0023Cert
