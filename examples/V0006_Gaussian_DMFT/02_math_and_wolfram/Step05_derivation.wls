Scompact = -(1/2)*(zD*(HDD*zD + HDt*zt + UwD*Gw + UpD*Gp + UmD*Gm) + zt*(HDt*zD + Htt*zt + Uwt*Gw + Upt*Gp + Umt*Gm) + Gw*(UwD*zD + Uwt*zt + Qww*Gw + Qwp*Gp + Qwm*Gm) + Gp*(UpD*zD + Upt*zt + Qwp*Gw + Qpp*Gp + Qpm*Gm) + Gm*(UmD*zD + Umt*zt + Qwm*Gw + Qpm*Gp + Qmm*Gm));
Sgrouped = -(1/2)*(HDD*zD^2 + 2*HDt*zD*zt + Htt*zt^2 + 2*UwD*Gw*zD + 2*Uwt*Gw*zt + 2*UpD*Gp*zD + 2*Upt*Gp*zt + 2*UmD*Gm*zD + 2*Umt*Gm*zt + Qww*Gw^2 + Qpp*Gp^2 + Qmm*Gm^2 + 2*Qwp*Gw*Gp + 2*Qwm*Gw*Gm + 2*Qpm*Gp*Gm);
AssertZero["step05_op_grouping_identity", Simplify[Scompact - Sgrouped]];
noiseConj = Qww*Fw^2 + 2*Qwp*Fw*Fp + Qpp*Fp^2 + Qmm*Fm^2 + 2*Qwm*Fw*Fm + 2*Qpm*Fp*Fm;
noiseFact = kc^2*Qww*Gw^2 + 2*kc*ka*Qwp*Gw*Gp + ka^2*Qpp*Gp^2 + km^2*Qmm*Gm^2 + 2*kc*km*Qwm*Gw*Gm + 2*ka*km*Qpm*Gp*Gm;
AssertZero["step05_quadratic_multiplier_Q_blocks", Simplify[(noiseConj /. {Fw -> kc*Gw, Fp -> ka*Gp, Fm -> km*Gm}) - noiseFact]];
