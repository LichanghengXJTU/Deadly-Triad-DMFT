lhs1 = -xi^2/2 - (tau + sigmu*xi)^2/(2*sigpi^2) + xi^2/2;
rhs1 = -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2;
AssertZero["step09_p1_importance_mean", Simplify[lhs1 - rhs1]];
lhs2 = -xi^2/2 + 2*(-(tau + sigmu*xi)^2/(2*sigpi^2) + xi^2/2);
rhs2 = -(h/(2*sigpi^2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h;
AssertZero["step09_p2_importance_second_moment", Simplify[(lhs2 - rhs2) /. {sigpi^2 -> 2*sigmu^2 - h, 1/sigpi^2 -> 1/(2*sigmu^2 - h)}]];
wick4 = WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt];
rhs4 = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[wick4 - rhs4]];
