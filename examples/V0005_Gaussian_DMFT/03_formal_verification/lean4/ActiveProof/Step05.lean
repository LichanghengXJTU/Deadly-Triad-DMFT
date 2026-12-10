import DMFTFoundations

noncomputable section
namespace V0005Cert
open DMFTFoundations

def quad2 (K : Mat) (u v : Vec) : ℝ :=
  u 0 * K 0 0 * v 0 + u 0 * K 0 1 * v 1 +
  u 1 * K 1 0 * v 0 + u 1 * K 1 1 * v 1

def HDD2 (Kdd : Mat) (ad : Vec) : ℝ := quad2 Kdd ad ad
def HDt2 (Kdt : Mat) (ad tv : Vec) : ℝ := quad2 Kdt ad tv
def Htt2 (Ktt : Mat) (tv : Vec) : ℝ := quad2 Ktt tv tv

def UwD2 (Kud : Mat) (ad fw : Vec) : ℝ := quad2 Kud ad fw
def UpD2 (Kup : Mat) (ad fp : Vec) : ℝ := quad2 Kup ad fp
def UmD2 (Kum : Mat) (ad fm : Vec) : ℝ := quad2 Kum ad fm

def Qww2 (Kpsi : Mat) (fw : Vec) : ℝ := quad2 Kpsi fw fw
def Qwp2 (Kpsi : Mat) (fw fp : Vec) : ℝ := quad2 Kpsi fw fp
def Qwm2 (Kpsi : Mat) (fw fm : Vec) : ℝ := quad2 Kpsi fw fm
def Qpp2 (Kpsi : Mat) (fp : Vec) : ℝ := quad2 Kpsi fp fp
def Qpm2 (Kpsi : Mat) (fp fm : Vec) : ℝ := quad2 Kpsi fp fm
def Qmm2 (Kpsi : Mat) (fm : Vec) : ℝ := quad2 Kpsi fm fm

def Sgrouped2
    (Kdd Kdt Ktt Kud Kup Kum Kpsi : Mat)
    (ad tv fw fp fm : Vec)
    (xw xp xm : ℝ) : ℝ :=
  HDD2 Kdd ad + 2 * HDt2 Kdt ad tv + Htt2 Ktt tv
  + 2 * (UwD2 Kud ad fw * xw + UpD2 Kup ad fp * xp + UmD2 Kum ad fm * xm)
  + (Qww2 Kpsi fw * xw ^ 2
      + 2 * Qwp2 Kpsi fw fp * xw * xp
      + 2 * Qwm2 Kpsi fw fm * xw * xm
      + Qpp2 Kpsi fp * xp ^ 2
      + 2 * Qpm2 Kpsi fp fm * xp * xm
      + Qmm2 Kpsi fm * xm ^ 2)

def Sexpanded2
    (Kdd Kdt Ktt Kud Kup Kum Kpsi : Mat)
    (ad tv fw fp fm : Vec)
    (xw xp xm : ℝ) : ℝ :=
  (ad 0 ^ 2 * Kdd 0 0
      + 2 * ad 0 * ad 1 * Kdd 0 1
      + ad 1 ^ 2 * Kdd 1 1)
  + 2 * (ad 0 * tv 0 * Kdt 0 0
      + ad 0 * tv 1 * Kdt 0 1
      + ad 1 * tv 0 * Kdt 1 0
      + ad 1 * tv 1 * Kdt 1 1)
  + (tv 0 ^ 2 * Ktt 0 0
      + 2 * tv 0 * tv 1 * Ktt 0 1
      + tv 1 ^ 2 * Ktt 1 1)
  + 2 * xw * (ad 0 * fw 0 * Kud 0 0
      + ad 0 * fw 1 * Kud 0 1
      + ad 1 * fw 0 * Kud 1 0
      + ad 1 * fw 1 * Kud 1 1)
  + 2 * xp * (ad 0 * fp 0 * Kup 0 0
      + ad 0 * fp 1 * Kup 0 1
      + ad 1 * fp 0 * Kup 1 0
      + ad 1 * fp 1 * Kup 1 1)
  + 2 * xm * (ad 0 * fm 0 * Kum 0 0
      + ad 0 * fm 1 * Kum 0 1
      + ad 1 * fm 0 * Kum 1 0
      + ad 1 * fm 1 * Kum 1 1)
  + xw ^ 2 * (fw 0 ^ 2 * Kpsi 0 0
      + 2 * fw 0 * fw 1 * Kpsi 0 1
      + fw 1 ^ 2 * Kpsi 1 1)
  + 2 * xw * xp * (fw 0 * fp 0 * Kpsi 0 0
      + fw 0 * fp 1 * Kpsi 0 1
      + fw 1 * fp 0 * Kpsi 1 0
      + fw 1 * fp 1 * Kpsi 1 1)
  + 2 * xw * xm * (fw 0 * fm 0 * Kpsi 0 0
      + fw 0 * fm 1 * Kpsi 0 1
      + fw 1 * fm 0 * Kpsi 1 0
      + fw 1 * fm 1 * Kpsi 1 1)
  + xp ^ 2 * (fp 0 ^ 2 * Kpsi 0 0
      + 2 * fp 0 * fp 1 * Kpsi 0 1
      + fp 1 ^ 2 * Kpsi 1 1)
  + 2 * xp * xm * (fp 0 * fm 0 * Kpsi 0 0
      + fp 0 * fm 1 * Kpsi 0 1
      + fp 1 * fm 0 * Kpsi 1 0
      + fp 1 * fm 1 * Kpsi 1 1)
  + xm ^ 2 * (fm 0 ^ 2 * Kpsi 0 0
      + 2 * fm 0 * fm 1 * Kpsi 0 1
      + fm 1 ^ 2 * Kpsi 1 1)

theorem v0005_step05_grouped_order_parameters
    (Kdd Kdt Ktt Kud Kup Kum Kpsi : Mat)
    (ad tv fw fp fm : Vec)
    (xw xp xm kc ka Gw Gpi : ℝ)
    (hdd : Kdd 0 1 = Kdd 1 0)
    (htt : Ktt 0 1 = Ktt 1 0)
    (hpsi : Kpsi 0 1 = Kpsi 1 0) :
    (Sexpanded2 Kdd Kdt Ktt Kud Kup Kum Kpsi ad tv fw fp fm xw xp xm
      = Sgrouped2 Kdd Kdt Ktt Kud Kup Kum Kpsi ad tv fw fp fm xw xp xm)
    ∧ ((kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)) := by
  constructor
  · unfold Sexpanded2 Sgrouped2 HDD2 HDt2 Htt2 UwD2 UpD2 UmD2 Qww2 Qwp2 Qwm2 Qpp2 Qpm2 Qmm2 quad2
    rw [← hdd, ← htt, ← hpsi]
    ring
  · ring

end V0005Cert

end
