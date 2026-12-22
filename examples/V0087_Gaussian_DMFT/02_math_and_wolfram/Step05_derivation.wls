Scompact = -(1/2)*(HDD*J1^2 + 2*HDt*J1*J2 + Htt*J2^2 + 2*UwD*J1*J3 + 2*Uwt*J2*J3 + Qww*J3^2 + 2*Qwp*J3*J4 + Qpp*J4^2);
Sgrouped = -(1/2)*HDD*J1^2 - HDt*J1*J2 - (1/2)*Htt*J2^2 - UwD*J1*J3 - Uwt*J2*J3 - (1/2)*Qww*J3^2 - Qwp*J3*J4 - (1/2)*Qpp*J4^2;
AssertZero["step05_op_grouping_identity", Expand[Scompact - Sgrouped]];
Qraw = (Fw + Fpi + Feta)^2;
Qsub = Expand[Qraw /. {Fw -> kc*Gw, Fpi -> ka*Gpi, Feta -> epsf}];
Qquad = Expand[kc^2*Gw^2 + ka^2*Gpi^2 + epsf^2 + 2*kc*ka*Gw*Gpi + 2*kc*epsf*Gw + 2*ka*epsf*Gpi];
AssertZero["step05_quadratic_multiplier_Q_blocks", Expand[Qsub - Qquad]];
