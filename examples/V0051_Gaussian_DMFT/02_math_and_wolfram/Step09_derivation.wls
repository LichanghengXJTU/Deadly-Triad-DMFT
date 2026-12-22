expP1L = -xi^2/2 + (-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2);
expP1R = -(1/2)*(sigmu/sigpi)^2*(xi + tau/sigmu)^2;
AssertZero["step09_p1_importance_mean", Simplify[expP1L - expP1R]];
expP2L = -xi^2/2 + 2*(-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2);
expP2R = -(h/(2*sigpi^2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h;
AssertZero["step09_p2_importance_second_moment", Simplify[(expP2L - expP2R) /. {sigpi^2 -> 2*sigmu^2 - h}]];
wickL = WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt];
wickR = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[wickL - wickR]];
