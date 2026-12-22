Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadInv = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadDet = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["step08_2x2_hst_completion", Simplify[quadInv - quadDet]];
phaseExpanded = Xhatw*(XwNext - Xw) + Xhatp*(XpNext - Xp) + Xhatm*(XmNext - Xm) - (Xhatw*Driftw + Xhatp*Driftp + Xhatm*Driftm) - (Xhatw*Zetaw + Xhatp*Zetap + Xhatm*Zetam);
phaseGrouped = Xhatw*(XwNext - (Xw + Driftw + Zetaw)) + Xhatp*(XpNext - (Xp + Driftp + Zetap)) + Xhatm*(XmNext - (Xm + Driftm + Zetam));
AssertZero["step08_langevin_phase_grouping", Expand[phaseExpanded - phaseGrouped]];
