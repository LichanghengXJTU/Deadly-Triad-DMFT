expP1 = -xi^2/2 + (-((tau + sigmu*xi)^2/(2*sigpi^2)) + xi^2/2);
compP1 = -(1/2)*(sigmu/sigpi)^2*(xi + tau/sigmu)^2;
AssertZero["step09_p1_importance_mean", Simplify[expP1 - compP1]];
expP2 = -xi^2/2 + 2*(-((tau + sigmu*xi)^2/(2*sigpi^2)) + xi^2/2);
compP2 = -(h/(2*sigpi^2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h;
AssertZero["step09_p2_importance_second_moment", Simplify[(expP2 - compP2) /. {sigpi^2 -> 2*sigmu^2 - h}]];
wickDeg4 = WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt];
wickAlt = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[wickDeg4 - wickAlt]];
