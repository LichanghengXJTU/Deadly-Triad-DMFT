import DMFTFoundations

noncomputable section

namespace V0191Cert

open DMFTFoundations

def Step05_kw (F rho Dlt : Vec) : Vec :=
  fun b => F b * rho b * Dlt b

def Step05_kpi (fstar rho Dlt R : Vec) (sig_pi2 : ℝ) : Vec :=
  fun b => fstar b * rho b * Dlt b * R b / sig_pi2

theorem v0191_ngq_step05_trace_Q_parameters
    (B : ℕ) (eta_w eta_pi sig_pi2 : ℝ)
    (F rho Dlt fstar R : Vec) :
    ((eta_w ^ 2 / ((B : ℝ) ^ 2)) *
        sumN B (fun b => (Step05_kw F rho Dlt b) ^ 2) =
      (eta_w ^ 2 / ((B : ℝ) ^ 2)) *
        sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Dlt b) ^ 2)) ∧
    (((eta_w * eta_pi) / ((B : ℝ) ^ 2)) *
        sumN B (fun b => Step05_kw F rho Dlt b * Step05_kpi fstar rho Dlt R sig_pi2 b) =
      ((eta_w * eta_pi) / ((B : ℝ) ^ 2)) *
        sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Dlt b) ^ 2 * R b / sig_pi2)) ∧
    ((eta_pi ^ 2 / ((B : ℝ) ^ 2)) *
        sumN B (fun b => (Step05_kpi fstar rho Dlt R sig_pi2 b) ^ 2) =
      (eta_pi ^ 2 / ((B : ℝ) ^ 2)) *
        sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Dlt b) ^ 2 * (R b) ^ 2 / (sig_pi2 ^ 2))) := by
  have hww : ∀ b, (Step05_kw F rho Dlt b) ^ 2 =
      (F b) ^ 2 * (rho b) ^ 2 * (Dlt b) ^ 2 := by
    intro b
    unfold Step05_kw
    ring
  have hwp : ∀ b, Step05_kw F rho Dlt b * Step05_kpi fstar rho Dlt R sig_pi2 b =
      F b * fstar b * (rho b) ^ 2 * (Dlt b) ^ 2 * R b / sig_pi2 := by
    intro b
    by_cases hs : sig_pi2 = 0
    · simp [Step05_kw, Step05_kpi, hs]
    · unfold Step05_kw Step05_kpi
      field_simp [hs]
      ring
  have hpp : ∀ b, (Step05_kpi fstar rho Dlt R sig_pi2 b) ^ 2 =
      (fstar b) ^ 2 * (rho b) ^ 2 * (Dlt b) ^ 2 * (R b) ^ 2 / (sig_pi2 ^ 2) := by
    intro b
    by_cases hs : sig_pi2 = 0
    · simp [Step05_kpi, hs]
    · unfold Step05_kpi
      field_simp [hs]
      ring
  have hsum_ww : sumN B (fun b => (Step05_kw F rho Dlt b) ^ 2) =
      sumN B (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Dlt b) ^ 2) := by
    exact sumN_ext B (fun b => (Step05_kw F rho Dlt b) ^ 2)
      (fun b => (F b) ^ 2 * (rho b) ^ 2 * (Dlt b) ^ 2)
      (fun i _hi => hww i)
  have hsum_wk : sumN B (fun b => Step05_kw F rho Dlt b * Step05_kpi fstar rho Dlt R sig_pi2 b) =
      sumN B (fun b => F b * fstar b * (rho b) ^ 2 * (Dlt b) ^ 2 * R b / sig_pi2) := by
    exact sumN_ext B (fun b => Step05_kw F rho Dlt b * Step05_kpi fstar rho Dlt R sig_pi2 b)
      (fun b => F b * fstar b * (rho b) ^ 2 * (Dlt b) ^ 2 * R b / sig_pi2)
      (fun i _hi => hwp i)
  have hsum_pp : sumN B (fun b => (Step05_kpi fstar rho Dlt R sig_pi2 b) ^ 2) =
      sumN B (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Dlt b) ^ 2 * (R b) ^ 2 / (sig_pi2 ^ 2)) := by
    exact sumN_ext B (fun b => (Step05_kpi fstar rho Dlt R sig_pi2 b) ^ 2)
      (fun b => (fstar b) ^ 2 * (rho b) ^ 2 * (Dlt b) ^ 2 * (R b) ^ 2 / (sig_pi2 ^ 2))
      (fun i _hi => hpp i)
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg (fun t => (eta_w ^ 2 / ((B : ℝ) ^ 2)) * t) hsum_ww
  · exact congrArg (fun t => ((eta_w * eta_pi) / ((B : ℝ) ^ 2)) * t) hsum_wk
  · exact congrArg (fun t => (eta_pi ^ 2 / ((B : ℝ) ^ 2)) * t) hsum_pp

end V0191Cert
