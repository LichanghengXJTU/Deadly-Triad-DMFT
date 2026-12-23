lam = 1 - gam;
Scompact = -(1/2)*(Daux^2*lam^2*gww - 2*Daux*lam*Fw*awd + Fw^2*rww + Taux^2*gpp - 2*Taux*Fp*app + Fp^2*rpp + 2*(Daux*lam*vwg*Taux - Daux*lam*vwrp*Fp - Taux*Fw*rwg + Fw*Fp*rwrp));
Sgrouped = -(1/2)*(lam^2*gww*HDD + gpp*Htt + 2*lam*vwg*HDt - 2*lam*awd*UwD - 2*lam*vwrp*UpD - 2*rwg*Uwt + 2*rwrp*Qwp - 2*app*Upt + rww*Qww + rpp*Qpp);
SgroupedSub = Sgrouped /. {HDD -> Daux^2, HDt -> Daux*Taux, Htt -> Taux^2, UwD -> Daux*Fw, Uwt -> Taux*Fw, UpD -> Daux*Fp, Upt -> Taux*Fp, Qww -> Fw^2, Qwp -> Fw*Fp, Qpp -> Fp^2};
AssertZero["step05_op_grouping_identity", Simplify[Scompact - SgroupedSub]];
QquadRaw = Fwc^2*xw + 2*Fwc*Fac*xwp + Fac^2*xp;
QquadSub = (QquadRaw /. Fwc -> kcx*Gwc) /. Fac -> kax*Gac;
QquadScaled = kcx^2*Gwc^2*xw + 2*kcx*kax*Gwc*Gac*xwp + kax^2*Gac^2*xp;
AssertZero["step05_quadratic_multiplier_Q_blocks", Simplify[QquadSub - QquadScaled]];
