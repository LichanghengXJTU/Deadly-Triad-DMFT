import DMFTFoundations

noncomputable section

namespace V0004Cert

open DMFTFoundations

def ScompactCore05 (HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD : ℝ) : ℝ :=
  (UwD + Qww * Aw + Qwp * Ap) *
      (HDD * (UwD + Qww * Aw + Qwp * Ap) +
        HDt * (UpD + Qwp * Aw + Qpp * Ap)) +
    (UpD + Qwp * Aw + Qpp * Ap) *
      (HDt * (UwD + Qww * Aw + Qwp * Ap) +
        Htt * (UpD + Qwp * Aw + Qpp * Ap))

def SgroupedCore05 (HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD : ℝ) : ℝ :=
  HDD * (UwD + Qww * Aw + Qwp * Ap) ^ 2 +
    2 * HDt * (UwD + Qww * Aw + Qwp * Ap) *
      (UpD + Qwp * Aw + Qpp * Ap) +
    Htt * (UpD + Qwp * Aw + Qpp * Ap) ^ 2

def Scompact05 (HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD : ℝ) : ℝ :=
  (- (1 / 2)) * ScompactCore05 HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD

def Sgrouped05 (HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD : ℝ) : ℝ :=
  (- (1 / 2)) * SgroupedCore05 HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD

def Qnoise05 (kc ka Gw Gpi Geta epsf qww qwp qpp qwe qpe qee : ℝ) : ℝ :=
  qww * (kc * Gw) ^ 2 +
    2 * qwp * (kc * Gw) * (ka * Gpi) +
    qpp * (ka * Gpi) ^ 2 +
    2 * qwe * (kc * Gw) * (epsf * Geta) +
    2 * qpe * (ka * Gpi) * (epsf * Geta) +
    qee * (epsf * Geta) ^ 2

def Qscaled05 (kc ka Gw Gpi Geta epsf qww qwp qpp qwe qpe qee : ℝ) : ℝ :=
  qww * kc ^ 2 * Gw ^ 2 +
    2 * qwp * (kc * ka) * (Gw * Gpi) +
    qpp * ka ^ 2 * Gpi ^ 2 +
    2 * qwe * kc * epsf * (Gw * Geta) +
    2 * qpe * ka * epsf * (Gpi * Geta) +
    qee * epsf ^ 2 * Geta ^ 2

theorem v0004_step05_grouped_order_parameters
    (kc ka Gw Gpi Geta epsf : ℝ)
    (qww qwp qpp qwe qpe qee : ℝ)
    (HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD : ℝ) :
    (Scompact05 HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD =
        Sgrouped05 HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD) ∧
      ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)) ∧
        (Qnoise05 kc ka Gw Gpi Geta epsf qww qwp qpp qwe qpe qee =
          Qscaled05 kc ka Gw Gpi Geta epsf qww qwp qpp qwe qpe qee) := by
  constructor
  · have hcore : ScompactCore05 HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD =
        SgroupedCore05 HDD HDt Htt UwD Qww Qwp Qpp Aw Ap UpD := by
      unfold ScompactCore05 SgroupedCore05
      ring
    unfold Scompact05 Sgrouped05
    rw [hcore]
  · constructor
    · ring
    · unfold Qnoise05 Qscaled05
      ring

end V0004Cert

end
