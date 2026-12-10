Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = (Dot[Transpose[uVec], Inverse[Hmat], uVec])[[1, 1]];
quadExplicit = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadExplicit]];
phaseL = XhW*(XnWnext - XnW) + XhP*(XnPnext - XnP) + XhM*(XnMnext - XnM) + XhE*(XnEnext - XnE) - (XhW*DriftW + XhP*DriftP + XhM*DriftM + XhE*DriftE) - (XhW*zetaW + XhP*zetaP + XhM*zetaM + XhE*zetaE);
phaseR = XhW*(XnWnext - (XnW + DriftW + zetaW)) + XhP*(XnPnext - (XnP + DriftP + zetaP)) + XhM*(XnMnext - (XnM + DriftM + zetaM)) + XhE*(XnEnext - (XnE + DriftE + zetaE));
AssertZero["step08_langevin_phase_grouping", Simplify[phaseL - phaseR]];
