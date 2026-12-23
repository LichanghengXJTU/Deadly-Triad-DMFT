DeclarePositive["B","Ndim","Mdim"];
Scompact = -(1/2)*(lD*v1 + ltau*v2 - Fw*v3 - Fpi*v4)^2;
Sgrouped = -(1/2)*(HDD*v1^2 + 2*HDtau*v1*v2 + HtauTau*v2^2 + Qww*v3^2 + 2*Qwp*v3*v4 + Qpp*v4^2 - 2*UwD*v1*v3 - 2*UwT*v2*v3 - 2*UpiD*v1*v4 - 2*UpiT*v2*v4);
SgroupedSub = Sgrouped /. {HDD -> lD^2, HDtau -> lD*ltau, HtauTau -> ltau^2, UwD -> Fw*lD, UwT -> Fw*ltau, UpiD -> Fpi*lD, UpiT -> Fpi*ltau, Qww -> Fw^2, Qwp -> Fw*Fpi, Qpp -> Fpi^2};
AssertZero["step05_op_grouping_identity", Simplify[Scompact - SgroupedSub]];
Qnoise = Fw^2 + 2*Fw*Fpi + Fpi^2;
Qsub = Qnoise /. {Fw -> kc*Gw, Fpi -> ka*Gpi};
Qblocks = kc^2*Gw^2 + (kc*ka)*2*Gw*Gpi + ka^2*Gpi^2;
AssertZero["step05_quadratic_multiplier_Q_blocks", Expand[Qsub - Qblocks]];
