import DMFTFoundations

set_option maxHeartbeats 800000

noncomputable section

namespace V0023Cert

open DMFTFoundations

theorem v0023_step05_grouped_order_parameters
    (Hdd Hdt Htt UwD UwT UpD UpT UmD UmT Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (Xd Xt Xhw Xhp Xhm : ℝ)
    (kc ka km Gw Gpi Gmu : ℝ) :
    (Hdd*Xd*Xd + Hdt*Xd*Xt + Hdt*Xt*Xd + Htt*Xt*Xt
     + UwD*Xd*Xhw + UwD*Xhw*Xd + UwT*Xt*Xhw + UwT*Xhw*Xt
     + UpD*Xd*Xhp + UpD*Xhp*Xd + UpT*Xt*Xhp + UpT*Xhp*Xt
     + UmD*Xd*Xhm + UmD*Xhm*Xd + UmT*Xt*Xhm + UmT*Xhm*Xt
     + Qww*Xhw*Xhw + Qpp*Xhp*Xhp + Qmm*Xhm*Xhm
     + Qwp*Xhw*Xhp + Qwp*Xhp*Xhw
     + Qwm*Xhw*Xhm + Qwm*Xhm*Xhw
     + Qpm*Xhp*Xhm + Qpm*Xhm*Xhp)
    =
    (Hdd*Xd^2 + 2*Hdt*Xd*Xt + Htt*Xt^2
     + 2*UwD*Xd*Xhw + 2*UwT*Xt*Xhw
     + 2*UpD*Xd*Xhp + 2*UpT*Xt*Xhp
     + 2*UmD*Xd*Xhm + 2*UmT*Xt*Xhm
     + Qww*Xhw^2 + Qpp*Xhp^2 + Qmm*Xhm^2
     + 2*Qwp*Xhw*Xhp + 2*Qwm*Xhw*Xhm + 2*Qpm*Xhp*Xhm)
    ∧ (kc * Gw) * (ka * Gpi) = (kc * ka) * (Gw * Gpi)
    ∧ (Qww*(kc*Gw)^2 + Qpp*(ka*Gpi)^2 + Qmm*(km*Gmu)^2
       + 2*Qwp*(kc*Gw)*(ka*Gpi) + 2*Qwm*(kc*Gw)*(km*Gmu)
       + 2*Qpm*(ka*Gpi)*(km*Gmu)
       = Qww*kc^2*Gw^2 + Qpp*ka^2*Gpi^2 + Qmm*km^2*Gmu^2
       + 2*Qwp*(kc*ka)*(Gw*Gpi) + 2*Qwm*(kc*km)*(Gw*Gmu)
       + 2*Qpm*(ka*km)*(Gpi*Gmu)) := by
  constructor
  · ring
  constructor
  · ring
  · ring

end V0023Cert

end
