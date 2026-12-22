Scompact = -(1/2)*(Bbatch^2*(HDD*UwD^2 + 2*HDD*UwD*UpD + HDD*UpD^2 + 2*HDt*UwD*Uwt + 2*HDt*UwD*Upt + 2*HDt*UpD*Uwt + 2*HDt*UpD*Upt + Htt*Uwt^2 + 2*Htt*Uwt*Upt + Htt*Upt^2) + Bbatch*Qww + 2*Bbatch*Qwp + Bbatch*Qpp);
Sgrouped = -(1/2)*(Bbatch^2*(HDD*(UwD + UpD)^2 + 2*HDt*(UwD + UpD)*(Uwt + Upt) + Htt*(Uwt + Upt)^2) + Bbatch*(Qww + 2*Qwp + Qpp));
AssertZero["step05_op_grouping_identity", Simplify[Scompact - Sgrouped]];
Qmat = {{qww, qwp}, {qwp, qpp}};
Fvec = {{kc*Gw}, {ka*Gpi}};
quadMat = Dot[Transpose[Fvec], Qmat, Fvec];
quadSub = quadMat[[1, 1]];
quadExpanded = qww*kc^2*Gw^2 + 2*qwp*kc*ka*Gw*Gpi + qpp*ka^2*Gpi^2;
AssertZero["step05_quadratic_multiplier_Q_blocks", Simplify[quadSub - quadExpanded]];
