import DMFTFoundations

noncomputable section

namespace V0038Cert

open DMFTFoundations

def macroBQ
    (Hdd Hdt Htt lD lT : ℝ)
    (UwD UpiD UmuD UeD UwT UpiT UmuT UeT : ℝ)
    (zW zP zM zE : ℝ)
    (Qww Qpp Qmm Qee Qwp Qwe Qpe Qwm Qpm Qme : ℝ) : ℝ :=
  Hdd * lD ^ 2 + 2 * Hdt * lD * lT + Htt * lT ^ 2 +
    2 * (UwD * zW * lD + UpiD * zP * lD + UmuD * zM * lD + UeD * zE * lD +
      UwT * zW * lT + UpiT * zP * lT + UmuT * zM * lT + UeT * zE * lT) +
    Qww * zW ^ 2 + Qpp * zP ^ 2 + Qmm * zM ^ 2 + Qee * zE ^ 2 +
    2 * Qwp * zW * zP + 2 * Qwe * zW * zE + 2 * Qpe * zP * zE +
    2 * Qwm * zW * zM + 2 * Qpm * zP * zM + 2 * Qme * zM * zE

def macroBQEmp
    (HddEmp HdtEmp HttEmp lD lT : ℝ)
    (UwDEmp UpiDEmp UmuDEmp UeDEmp UwTEmp UpiTEmp UmuTEmp UeTEmp : ℝ)
    (zW zP zM zE : ℝ)
    (QwwEmp QppEmp QmmEmp QeeEmp QwpEmp QweEmp QpeEmp QwmEmp QpmEmp QmeEmp : ℝ) : ℝ :=
  HddEmp * lD ^ 2 + 2 * HdtEmp * lD * lT + HttEmp * lT ^ 2 +
    2 * (UwDEmp * zW * lD + UpiDEmp * zP * lD + UmuDEmp * zM * lD + UeDEmp * zE * lD +
      UwTEmp * zW * lT + UpiTEmp * zP * lT + UmuTEmp * zM * lT + UeTEmp * zE * lT) +
    QwwEmp * zW ^ 2 + QppEmp * zP ^ 2 + QmmEmp * zM ^ 2 + QeeEmp * zE ^ 2 +
    2 * QwpEmp * zW * zP + 2 * QweEmp * zW * zE + 2 * QpeEmp * zP * zE +
    2 * QwmEmp * zW * zM + 2 * QpmEmp * zP * zM + 2 * QmeEmp * zM * zE

def macroOlag
    (Lh Lu Lq : ℝ)
    (Hdd Hdt Htt : ℝ)
    (UwD UpiD UmuD UeD UwT UpiT UmuT UeT : ℝ)
    (Qww Qwp Qwm Qwe Qpp Qpm Qpe Qmm Qme Qee : ℝ) : ℝ :=
  Lh * (Hdd + Hdt + Htt) +
    Lu * (UwD + UpiD + UmuD + UeD + UwT + UpiT + UmuT + UeT) +
    Lq * (Qww + Qwp + Qwm + Qwe + Qpp + Qpm + Qpe + Qmm + Qme + Qee)

def macroOempLag
    (Lh Lu Lq : ℝ)
    (HddEmp HdtEmp HttEmp : ℝ)
    (UwDEmp UpiDEmp UmuDEmp UeDEmp UwTEmp UpiTEmp UmuTEmp UeTEmp : ℝ)
    (QwwEmp QwpEmp QwmEmp QweEmp QppEmp QpmEmp QpeEmp QmmEmp QmeEmp QeeEmp : ℝ) : ℝ :=
  Lh * (HddEmp + HdtEmp + HttEmp) +
    Lu * (UwDEmp + UpiDEmp + UmuDEmp + UeDEmp + UwTEmp + UpiTEmp + UmuTEmp + UeTEmp) +
    Lq * (QwwEmp + QwpEmp + QwmEmp + QweEmp + QppEmp + QpmEmp + QpeEmp + QmmEmp + QmeEmp + QeeEmp)

def macroSource (Jeta etaPar : ℝ) : ℝ := Jeta * etaPar

def macroSpair (Olag : ℝ) : ℝ := -Olag

def macroSAC (BQ OempLag Source : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * BQ + OempLag + Source

def macroStraj (BQ BQEmp Olag OempLag : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (BQ - BQEmp) + (Olag - OempLag)

def macroSGA (BQEmp Source : ℝ) : ℝ :=
  Source - (1 / 2 : ℝ) * BQEmp

theorem v0038_step06_macro_action_three_part_split
    (N M B : ℕ) (kw kpi keta : ℝ)
    (Hdd Hdt Htt lD lT : ℝ)
    (UwD UpiD UmuD UeD UwT UpiT UmuT UeT : ℝ)
    (zW zP zM zE : ℝ)
    (Qww Qpp Qmm Qee Qwp Qwe Qpe Qwm Qpm Qme : ℝ)
    (HddEmp HdtEmp HttEmp : ℝ)
    (UwDEmp UpiDEmp UmuDEmp UeDEmp UwTEmp UpiTEmp UmuTEmp UeTEmp : ℝ)
    (QwwEmp QppEmp QmmEmp QeeEmp QwpEmp QweEmp QpeEmp QwmEmp QpmEmp QmeEmp : ℝ)
    (Lh Lu Lq Jeta etaPar : ℝ) :
    macroSpair (macroOlag Lh Lu Lq Hdd Hdt Htt UwD UpiD UmuD UeD UwT UpiT UmuT UeT Qww Qwp Qwm Qwe Qpp Qpm Qpe Qmm Qme Qee)
      + macroSAC (macroBQ Hdd Hdt Htt lD lT UwD UpiD UmuD UeD UwT UpiT UmuT UeT zW zP zM zE Qww Qpp Qmm Qee Qwp Qwe Qpe Qwm Qpm Qme)
          (macroOempLag Lh Lu Lq HddEmp HdtEmp HttEmp UwDEmp UpiDEmp UmuDEmp UeDEmp UwTEmp UpiTEmp UmuTEmp UeTEmp QwwEmp QwpEmp QwmEmp QweEmp QppEmp QpmEmp QpeEmp QmmEmp QmeEmp QeeEmp)
          (macroSource Jeta etaPar)
      + macroStraj (macroBQ Hdd Hdt Htt lD lT UwD UpiD UmuD UeD UwT UpiT UmuT UeT zW zP zM zE Qww Qpp Qmm Qee Qwp Qwe Qpe Qwm Qpm Qme)
          (macroBQEmp HddEmp HdtEmp HttEmp lD lT UwDEmp UpiDEmp UmuDEmp UeDEmp UwTEmp UpiTEmp UmuTEmp UeTEmp zW zP zM zE QwwEmp QppEmp QmmEmp QeeEmp QwpEmp QweEmp QpeEmp QwmEmp QpmEmp QmeEmp)
          (macroOlag Lh Lu Lq Hdd Hdt Htt UwD UpiD UmuD UeD UwT UpiT UmuT UeT Qww Qwp Qwm Qwe Qpp Qpm Qpe Qmm Qme Qee)
          (macroOempLag Lh Lu Lq HddEmp HdtEmp HttEmp UwDEmp UpiDEmp UmuDEmp UeDEmp UwTEmp UpiTEmp UmuTEmp UeTEmp QwwEmp QwpEmp QwmEmp QweEmp QppEmp QpmEmp QpeEmp QmmEmp QmeEmp QeeEmp)
      = macroSGA (macroBQEmp HddEmp HdtEmp HttEmp lD lT UwDEmp UpiDEmp UmuDEmp UeDEmp UwTEmp UpiTEmp UmuTEmp UeTEmp zW zP zM zE QwwEmp QppEmp QmmEmp QeeEmp QwpEmp QweEmp QpeEmp QwmEmp QpmEmp QmeEmp)
          (macroSource Jeta etaPar) := by
  unfold macroSpair macroSAC macroStraj macroSGA
  ring

end V0038Cert
end
