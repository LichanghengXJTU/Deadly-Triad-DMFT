LHS1 = -xi^2/2 + (-((tau + sigmu*xi)^2/(2*sigpi^2)) + xi^2/2);
RHS1 = -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2;
AssertZero["step09_p1_importance_mean", Simplify[LHS1 - RHS1]];
LHS2 = -xi^2/2 + 2*(-((tau + sigmu*xi)^2/(2*sigpi^2)) + xi^2/2);
RHS2 = -(h/(2*sigpi^2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h;
AssertZero["step09_p2_importance_second_moment", Simplify[(LHS2 - RHS2) /. {sigpi^2 -> 2*sigmu^2 - h}]];
LHS3 = WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt];
RHS3 = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[LHS3 - RHS3]];
