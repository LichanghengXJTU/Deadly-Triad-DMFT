lhs1 = -xi^2/2 + (-((tau + sigmu*xi)^2/(2*sigpi^2)) + xi^2/2);
rhs1 = -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2;
AssertZero["step09_p1_importance_mean", Simplify[lhs1 - rhs1]];
lhs2 = -xi^2/2 + 2*(-((tau + sigmu*xi)^2/(2*sigpi^2)) + xi^2/2);
rhs2 = -(hVar/(2*sigpi^2))*(xi + (2*sigmu/hVar)*tau)^2 + tau^2/hVar;
AssertZero["step09_p2_importance_second_moment", Simplify[(lhs2 - rhs2) /. {hVar -> 2*sigmu^2 - sigpi^2}]];
wickVal = WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt];
wickRef = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[wickVal - wickRef]];
