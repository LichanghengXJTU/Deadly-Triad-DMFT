Scompact = Hdd*Xd*Xd + Hdt*Xd*Xt + Hdt*Xt*Xd + Htt*Xt*Xt + UwD*Xd*Xhw + UwD*Xhw*Xd + UwT*Xt*Xhw + UwT*Xhw*Xt + UpD*Xd*Xhp + UpD*Xhp*Xd + UpT*Xt*Xhp + UpT*Xhp*Xt + UmD*Xd*Xhm + UmD*Xhm*Xd + UmT*Xt*Xhm + UmT*Xhm*Xt + Qww*Xhw*Xhw + Qpp*Xhp*Xhp + Qmm*Xhm*Xhm + Qwp*Xhw*Xhp + Qwp*Xhp*Xhw + Qwm*Xhw*Xhm + Qwm*Xhm*Xhw + Qpm*Xhp*Xhm + Qpm*Xhm*Xhp;
Sgrouped = Hdd*Xd^2 + 2*Hdt*Xd*Xt + Htt*Xt^2 + 2*UwD*Xd*Xhw + 2*UwT*Xt*Xhw + 2*UpD*Xd*Xhp + 2*UpT*Xt*Xhp + 2*UmD*Xd*Xhm + 2*UmT*Xt*Xhm + Qww*Xhw^2 + Qpp*Xhp^2 + Qmm*Xhm^2 + 2*Qwp*Xhw*Xhp + 2*Qwm*Xhw*Xhm + 2*Qpm*Xhp*Xhm;
AssertZero["step05_op_grouping_identity", Expand[Scompact - Sgrouped]];
Qconj = Qww*Fw^2 + Qpp*Fp^2 + Qmm*Fm^2 + 2*Qwp*Fw*Fp + 2*Qwm*Fw*Fm + 2*Qpm*Fp*Fm;
Qscaled = Qww*kc^2*Gw^2 + Qpp*ka^2*Gp^2 + Qmm*km^2*Gm^2 + 2*Qwp*kc*ka*Gw*Gp + 2*Qwm*kc*km*Gw*Gm + 2*Qpm*ka*km*Gp*Gm;
AssertZero["step05_quadratic_multiplier_Q_blocks", Expand[(Qconj /. {Fw -> kc*Gw, Fp -> ka*Gp, Fm -> km*Gm}) - Qscaled]];
