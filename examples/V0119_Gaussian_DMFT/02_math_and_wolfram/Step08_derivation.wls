Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {uTau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadNum = (Htt*uD^2 - 2*Hdt*uD*uTau + Hdd*uTau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadNum]];
Lphase = XhW*(XWnext - XWn) - XhW*bW - XhW*zW + XhP*(XPnext - XPn) - XhP*bP - XhP*zP + XhM*(XMnext - XMn) - XhM*bM - XhM*zM;
Rphase = XhW*(XWnext - (XWn + bW + zW)) + XhP*(XPnext - (XPn + bP + zP)) + XhM*(XMnext - (XMn + bM + zM));
AssertZero["step08_langevin_phase_grouping", Simplify[Lphase - Rphase]];
