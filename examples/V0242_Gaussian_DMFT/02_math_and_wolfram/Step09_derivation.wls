p1L = -xi^2/2 + (-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2);
p1R = -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2;
AssertZero["step09_p1_importance_mean", Simplify[p1L - p1R]];
p2L = -xi^2/2 + 2*(-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2);
p2R = -(hval/(2*sigpi^2))*(xi + (2*sigmu/hval)*tau)^2 + tau^2/hval;
AssertZero["step09_p2_importance_second_moment", Simplify[(p2L - p2R) /. {sigpi^2 -> 2*sigmu^2 - hval}]];
wickL = WickExpectation2D[Dlt^2*tau^2, Dlt, tau, mD, mt, Cdd, Cdt, Ctt];
wickR = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[wickL - wickR]];
