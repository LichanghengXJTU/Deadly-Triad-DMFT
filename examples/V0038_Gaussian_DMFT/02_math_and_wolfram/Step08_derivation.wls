Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadDet = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadDet]];
phaseLeft = XhW*(XnW - XW) + XhPi*(XnPi - XPi) + XhMu*(XnMu - XMu) + XhEta*(XnEta - XEta) - XhW*bW - XhPi*bPi - XhMu*bMu - XhEta*bEta - XhW*zW - XhPi*zPi - XhMu*zMu - XhEta*zEta;
phaseRight = XhW*(XnW - (XW + bW + zW)) + XhPi*(XnPi - (XPi + bPi + zPi)) + XhMu*(XnMu - (XMu + bMu + zMu)) + XhEta*(XnEta - (XEta + bEta + zEta));
AssertZero["step08_langevin_phase_grouping", Expand[phaseLeft - phaseRight]];
