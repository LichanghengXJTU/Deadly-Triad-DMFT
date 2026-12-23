lhsP1 = -xi^2/2 + (-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2);
rhsP1 = -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2;
AssertZero["step09_p1_importance_mean", Simplify[lhsP1 - rhsP1]];
lhsP2 = -xi^2/2 + 2*(-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2);
rhsP2 = -(hS/(2*sigpi^2))*(xi + (2*sigmu/hS)*tau)^2 + tau^2/hS;
AssertZero["step09_p2_importance_second_moment", Simplify[(lhsP2 - rhsP2) /. {sigpi^2 -> 2*sigmu^2 - hS}]];
wickVal = WickExpectation2D[Dvar^2*tau^2, Dvar, tau, mD, mt, Cdd, Cdt, Ctt];
wickTarget = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[wickVal - wickTarget]];
