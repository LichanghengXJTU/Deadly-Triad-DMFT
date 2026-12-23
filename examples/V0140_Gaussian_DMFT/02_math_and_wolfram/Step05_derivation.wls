GramMat = {{HDD, HDt, UwD, UpD}, {HDt, Htt, UwT, UpT}, {UwD, UwT, Qww, Qwp}, {UpD, UpT, Qwp, Qpp}};
Jcoef = {{Dhat}, {That}, {-gw}, {-gp}};
Scompact = -(1/2)*Dot[Transpose[Jcoef], GramMat, Jcoef][[1, 1]];
Sgrouped = -(1/2)*(HDD*Dhat^2 + 2*HDt*Dhat*That + Htt*That^2 + Qww*gw^2 + Qpp*gp^2 + 2*Qwp*gw*gp - 2*UwD*Dhat*gw - 2*UpD*Dhat*gp - 2*UwT*That*gw - 2*UpT*That*gp);
AssertZero["step05_op_grouping_identity", Simplify[Scompact - Sgrouped]];
Qnoise = Fw^2 + 2*Fw*Fp + Fp^2 + Feta^2;
Qsub = Qnoise /. {Fw -> kc*Gw, Fp -> ka*Gp, Feta -> epsf};
Qscaled = kc^2*Gw^2 + 2*kc*ka*Gw*Gp + ka^2*Gp^2 + epsf^2;
AssertZero["step05_quadratic_multiplier_Q_blocks", Simplify[Qsub - Qscaled]];
