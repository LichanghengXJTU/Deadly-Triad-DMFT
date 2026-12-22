import DMFTFoundations

noncomputable section

namespace V0128Cert

open DMFTFoundations

theorem v0128_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks)
    (B_r inv_sN inv_sM gamma kw kpi kmu cw cpi cmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) (X Xhat : Param3) :
    S_traj_single_exponent cw cpi cmu yD ytau Fw Fpi Fmu
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) =
      -(1 / 2) * (yD ^ 2 * Hdd + 2 * yD * ytau * Hdt + ytau ^ 2 * Htt) ∧
    S_collective_pair B_r
        (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
        (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 := by
  have h := eq16_causal_saddle_traj_and_susceptibility_reduction
    (N := N) (M := M) (KB := KB)
    (B_r := B_r) (inv_sN := inv_sN) (inv_sM := inv_sM)
    (gamma := gamma) (kw := kw) (kpi := kpi) (kmu := kmu)
    (cw := cw) (cpi := cpi) (cmu := cmu)
    (yD := yD) (ytau := ytau) (Fw := Fw) (Fpi := Fpi) (Fmu := Fmu)
    (Hdd := Hdd) (Hdt := Hdt) (Htt := Htt)
    (Qww := Qww) (Qpp := Qpp) (Qmm := Qmm)
    (Qwp := Qwp) (Qwm := Qwm) (Qpm := Qpm)
    (LUwd := LUwd) (LUwt := LUwt) (LUpd := LUpd) (LUpt := LUpt)
    (LUmd := LUmd) (LUmt := LUmt)
    (w_R := w_R) (X := X) (Xhat := Xhat)
  exact ⟨h.1, h.2.1⟩

end V0128Cert
