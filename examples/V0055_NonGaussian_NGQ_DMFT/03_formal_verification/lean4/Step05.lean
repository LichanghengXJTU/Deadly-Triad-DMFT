import DMFTFoundations

noncomputable section

namespace V0055Cert

open DMFTFoundations

def Step05_batchScale (B : ℕ) : ℝ :=
  1 / ((B : ℝ) ^ 2)

def Step05_qwwRaw (K : Mat) (kc f rho delta : Vec) (b c : ℕ) : ℝ :=
  K b c * (kc b * f b * rho b * delta b) * (kc c * f c * rho c * delta c)

def Step05_qwwSplit (K : Mat) (kc f rho delta : Vec) (b c : ℕ) : ℝ :=
  K b c * (kc b * kc c) * (f b * f c) * (rho b * rho c) * (delta b * delta c)

def Step05_qppRaw (K : Mat) (ka Ftr rho delta Ract : Vec) (sig_pi : ℝ) (b c : ℕ) : ℝ :=
  K b c * (ka b * Ftr b * rho b * delta b * (Ract b / sig_pi ^ 2)) *
          (ka c * Ftr c * rho c * delta c * (Ract c / sig_pi ^ 2))

def Step05_qppSplit (K : Mat) (ka Ftr rho delta Ract : Vec) (sig_pi : ℝ) (b c : ℕ) : ℝ :=
  K b c * (ka b * ka c) * (Ftr b * Ftr c) * (rho b * rho c) *
    (delta b * delta c) * ((Ract b * Ract c) / sig_pi ^ 4)

def Step05_qwpiRaw (K : Mat) (kc ka f Ftr rho delta Ract : Vec) (sig_pi : ℝ) (b c : ℕ) : ℝ :=
  K b c * (kc b * f b * rho b * delta b) *
          (ka c * Ftr c * rho c * delta c * (Ract c / sig_pi ^ 2))

def Step05_qwpiSplit (K : Mat) (kc ka f Ftr rho delta Ract : Vec) (sig_pi : ℝ) (b c : ℕ) : ℝ :=
  K b c * (kc b * ka c) * (f b * Ftr c) * (rho b * rho c) *
    (delta b * delta c) * (Ract c / sig_pi ^ 2)

theorem v0055_ngq_step05_trace_Q_parameters
    (B : ℕ) (K : Mat) (kc ka f Ftr rho delta Ract : Vec)
    (sig_pi : ℝ) (hsp : sig_pi ≠ 0) :
    Step05_batchScale B *
      sumN B (fun b => sumN B (fun c => Step05_qwwRaw K kc f rho delta b c)) =
    Step05_batchScale B *
      sumN B (fun b => sumN B (fun c => Step05_qwwSplit K kc f rho delta b c)) ∧
    Step05_batchScale B *
      sumN B (fun b => sumN B (fun c => Step05_qppRaw K ka Ftr rho delta Ract sig_pi b c)) =
    Step05_batchScale B *
      sumN B (fun b => sumN B (fun c => Step05_qppSplit K ka Ftr rho delta Ract sig_pi b c)) ∧
    Step05_batchScale B *
      sumN B (fun b => sumN B (fun c => Step05_qwpiRaw K kc ka f Ftr rho delta Ract sig_pi b c)) =
    Step05_batchScale B *
      sumN B (fun b => sumN B (fun c => Step05_qwpiSplit K kc ka f Ftr rho delta Ract sig_pi b c)) := by
  have hsp2 : sig_pi ^ 2 ≠ 0 := pow_ne_zero 2 hsp
  have hsp4 : sig_pi ^ 4 ≠ 0 := pow_ne_zero 4 hsp
  have _h38 := eq38_learned_4sector_coupled_second_moment_expansion
    0 0 0 (sig_pi ^ 2) 0 0 0 0 0 0 0 0 0 hsp2
  have hww :
      sumN B (fun b => sumN B (fun c => Step05_qwwRaw K kc f rho delta b c)) =
      sumN B (fun b => sumN B (fun c => Step05_qwwSplit K kc f rho delta b c)) := by
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    dsimp only [Step05_qwwRaw, Step05_qwwSplit]
    ring
  have hpp :
      sumN B (fun b => sumN B (fun c => Step05_qppRaw K ka Ftr rho delta Ract sig_pi b c)) =
      sumN B (fun b => sumN B (fun c => Step05_qppSplit K ka Ftr rho delta Ract sig_pi b c)) := by
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    dsimp only [Step05_qppRaw, Step05_qppSplit]
    field_simp [hsp, hsp2, hsp4] <;> ring
  have hwp :
      sumN B (fun b => sumN B (fun c => Step05_qwpiRaw K kc ka f Ftr rho delta Ract sig_pi b c)) =
      sumN B (fun b => sumN B (fun c => Step05_qwpiSplit K kc ka f Ftr rho delta Ract sig_pi b c)) := by
    apply sumN_ext
    intro b hb
    apply sumN_ext
    intro c hc
    dsimp only [Step05_qwpiRaw, Step05_qwpiSplit]
    field_simp [hsp, hsp2, hsp4] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hww]
  · rw [hpp]
  · rw [hwp]

end V0055Cert
