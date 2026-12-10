import DMFTFoundations

noncomputable section

namespace V0038Cert

open DMFTFoundations

theorem v0038_step05_grouped_order_parameters
    (d1 d2 t1 t2 g1 g2 p1 p2 e1 e2 : ℝ)
    (kc ka epsf Gw1 Gw2 Gpi1 Gpi2 Geta1 Geta2 : ℝ) :
    (let HDD : ℝ := d1 ^ 2 + d2 ^ 2
     let HDt : ℝ := d1 * t1 + d2 * t2
     let Htt : ℝ := t1 ^ 2 + t2 ^ 2
     let UwD : ℝ := g1 * d1 + g2 * d2
     let UpiD : ℝ := p1 * d1 + p2 * d2
     let UeD : ℝ := e1 * d1 + e2 * d2
     let UwT : ℝ := g1 * t1 + g2 * t2
     let UpiT : ℝ := p1 * t1 + p2 * t2
     let UeT : ℝ := e1 * t1 + e2 * t2
     let Qww : ℝ := g1 ^ 2 + g2 ^ 2
     let Qpp : ℝ := p1 ^ 2 + p2 ^ 2
     let Qee : ℝ := e1 ^ 2 + e2 ^ 2
     let Qwp : ℝ := g1 * p1 + g2 * p2
     let Qwe : ℝ := g1 * e1 + g2 * e2
     let Qpe : ℝ := p1 * e1 + p2 * e2
     let Scompact : ℝ :=
       -(1 / 2) * ((d1 + t1 + g1 + p1 + e1) ^ 2 +
         (d2 + t2 + g2 + p2 + e2) ^ 2)
     let Sgrouped : ℝ :=
       -(1 / 2) * (HDD + 2 * HDt + Htt + 2 * UwD + 2 * UpiD + 2 * UeD +
         2 * UwT + 2 * UpiT + 2 * UeT + Qww + Qpp + Qee + 2 * Qwp +
         2 * Qwe + 2 * Qpe)
     Scompact = Sgrouped) ∧
    ((kc * Gw1) * (ka * Gpi1) = (kc * ka) * (Gw1 * Gpi1)) ∧
    (let Fw1 : ℝ := kc * Gw1
     let Fw2 : ℝ := kc * Gw2
     let Fpi1 : ℝ := ka * Gpi1
     let Fpi2 : ℝ := ka * Gpi2
     let Feta1 : ℝ := epsf * Geta1
     let Feta2 : ℝ := epsf * Geta2
     let QwwNoise : ℝ := Fw1 ^ 2 + Fw2 ^ 2
     let QppNoise : ℝ := Fpi1 ^ 2 + Fpi2 ^ 2
     let QeeNoise : ℝ := Feta1 ^ 2 + Feta2 ^ 2
     let QwpNoise : ℝ := Fw1 * Fpi1 + Fw2 * Fpi2
     let QweNoise : ℝ := Fw1 * Feta1 + Fw2 * Feta2
     let QpeNoise : ℝ := Fpi1 * Feta1 + Fpi2 * Feta2
     let LHSnoise : ℝ :=
       QwwNoise + QppNoise + QeeNoise + 2 * QwpNoise + 2 * QweNoise +
         2 * QpeNoise
     let RHSnoise : ℝ :=
       kc ^ 2 * (Gw1 ^ 2 + Gw2 ^ 2) + ka ^ 2 * (Gpi1 ^ 2 + Gpi2 ^ 2) +
         epsf ^ 2 * (Geta1 ^ 2 + Geta2 ^ 2) +
         2 * kc * ka * (Gw1 * Gpi1 + Gw2 * Gpi2) +
         2 * kc * epsf * (Gw1 * Geta1 + Gw2 * Geta2) +
         2 * ka * epsf * (Gpi1 * Geta1 + Gpi2 * Geta2)
     LHSnoise = RHSnoise) := by
  dsimp only
  constructor
  · ring
  constructor
  · ring
  · ring

end V0038Cert

end
