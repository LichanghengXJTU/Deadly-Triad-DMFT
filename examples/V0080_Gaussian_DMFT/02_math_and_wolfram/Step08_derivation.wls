Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadClosed = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadClosed]];
lhsv = (XhW*(XwNext - Xw) + XhPi*(XpiNext - Xpi) + XhMu*(XmuNext - Xmu) + XhEta*(XetaNext - Xeta)) - (XhW*DriftW + XhPi*DriftPi + XhMu*DriftMu + XhEta*DriftEta) - (XhW*ZetaW + XhPi*ZetaPi + XhMu*ZetaMu + XhEta*ZetaEta);
rhsv = XhW*(XwNext - (Xw + DriftW + ZetaW)) + XhPi*(XpiNext - (Xpi + DriftPi + ZetaPi)) + XhMu*(XmuNext - (Xmu + DriftMu + ZetaMu)) + XhEta*(XetaNext - (Xeta + DriftEta + ZetaEta));
AssertZero["step08_langevin_phase_grouping", Simplify[lhsv - rhsv]];
