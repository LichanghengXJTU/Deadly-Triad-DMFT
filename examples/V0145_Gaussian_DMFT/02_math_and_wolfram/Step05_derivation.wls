Scompact = -(1/2)*(HDD*cD^2 + Htt*ct^2 + 2*HDt*cD*ct + 2*aw*(UwD*cD + Uwt*ct) + 2*ap*(UpiD*cD + Upit*ct) + 2*ae*(UetaD*cD + Uetat*ct) + Qww*aw^2 + Qpp*ap^2 + Qetaeta*ae^2 + 2*Qwp*aw*ap + 2*Qweta*aw*ae + 2*Qpieta*ap*ae);
Sgrouped = -(1/2)*(cD*(HDD*cD + HDt*ct + UwD*aw + UpiD*ap + UetaD*ae) + ct*(HDt*cD + Htt*ct + Uwt*aw + Upit*ap + Uetat*ae) + aw*(UwD*cD + Uwt*ct + Qww*aw + Qwp*ap + Qweta*ae) + ap*(UpiD*cD + Upit*ct + Qwp*aw + Qpp*ap + Qpieta*ae) + ae*(UetaD*cD + Uetat*ct + Qweta*aw + Qpieta*ap + Qetaeta*ae));
AssertZero["step05_op_grouping_identity", Expand[Scompact - Sgrouped]];
noiseCompact = (Qww*Fw^2 + 2*Qwp*Fw*Fpi + Qpp*Fpi^2 + 2*Qweta*Fw*Feta + 2*Qpieta*Fpi*Feta + Qetaeta*Feta^2) /. {Fw -> kc*Gw, Fpi -> ka*Gpi, Feta -> epsf};
noiseExplicit = Qww*kc^2*Gw^2 + 2*Qwp*kc*ka*Gw*Gpi + Qpp*ka^2*Gpi^2 + 2*Qweta*kc*Gw*epsf + 2*Qpieta*ka*Gpi*epsf + Qetaeta*epsf^2;
AssertZero["step05_quadratic_multiplier_Q_blocks", Expand[noiseCompact - noiseExplicit]];
