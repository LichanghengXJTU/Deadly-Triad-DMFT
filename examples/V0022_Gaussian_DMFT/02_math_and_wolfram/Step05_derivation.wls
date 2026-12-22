DeclarePositive["kc", "ka"];
Scompact = -(1/2)*(HDD*Jd^2 + 2*HDt*Jd*Jt + Htt*Jt^2 + 2*(UwD*Jd + UwT*Jt)*Jw + 2*(UpD*Jd + UpT*Jt)*Jp + 2*(UmD*Jd + UmT*Jt)*Jm + Qww*Jw^2 + 2*Qwp*Jw*Jp + 2*Qwm*Jw*Jm + Qpp*Jp^2 + 2*Qpm*Jp*Jm + Qmm*Jm^2);
Sgrouped = -(1/2)*HDD*Jd^2 - HDt*Jd*Jt - (1/2)*Htt*Jt^2 - UwD*Jw*Jd - UwT*Jw*Jt - UpD*Jp*Jd - UpT*Jp*Jt - UmD*Jm*Jd - UmT*Jm*Jt - (1/2)*Qww*Jw^2 - Qwp*Jw*Jp - Qwm*Jw*Jm - (1/2)*Qpp*Jp^2 - Qpm*Jp*Jm - (1/2)*Qmm*Jm^2;
AssertZero["step05_op_grouping_identity", Simplify[Scompact - Sgrouped]];
noiseOriginal = -(1/2)*(Qww*Fw^2 + 2*Qwp*Fw*Fp + Qpp*Fp^2);
noiseSub = noiseOriginal /. {Fw -> kc*Gw, Fp -> ka*Gp};
noiseScaled = -(1/2)*(Qww*kc^2*Gw^2 + 2*Qwp*kc*ka*Gw*Gp + Qpp*ka^2*Gp^2);
AssertZero["step05_quadratic_multiplier_Q_blocks", Simplify[noiseSub - noiseScaled]];
