step09P1Lhs = -xi^2/2 + (-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2);
step09P1Rhs = -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2;
AssertZero["step09_p1_importance_mean", Simplify[step09P1Lhs - step09P1Rhs]];
step09P2Lhs = -xi^2/2 + 2*(-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2);
step09P2Rhs = -(h/(2*sigpi^2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h;
AssertZero["step09_p2_importance_second_moment", Simplify[(step09P2Lhs - step09P2Rhs) /. {sigpi^2 -> 2*sigmu^2 - h}]];
wickLhs = WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt];
wickRhs = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Expand[wickLhs - wickRhs]];
