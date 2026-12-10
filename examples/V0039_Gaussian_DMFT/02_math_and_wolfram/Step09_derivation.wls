p1ExponentLHS = -xi^2/2 + (-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2);
p1ExponentRHS = -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2;
AssertZero["step09_p1_importance_mean", Simplify[p1ExponentLHS - p1ExponentRHS]];
p2ExponentLHS = -xi^2/2 + 2*(-((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2);
p2ExponentRHS = -(h/(2*sigpi^2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h;
AssertZero["step09_p2_importance_second_moment", Simplify[(p2ExponentLHS - p2ExponentRHS) /. {sigpi^2 -> 2*sigmu^2 - h}]];
wickLHS = WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt];
wickRHS = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[wickLHS - wickRHS]];
