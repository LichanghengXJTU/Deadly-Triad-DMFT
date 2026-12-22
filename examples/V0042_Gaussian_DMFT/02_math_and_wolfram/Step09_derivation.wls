LHSexpP1 = -xi^2/2 + (-((tau + sigmu*xi)^2)/(2*sigpi2) + xi^2/2);
RHSexpP1 = -(sigmu^2/(2*sigpi2))*(xi + tau/sigmu)^2;
AssertZero["step09_p1_importance_mean", Expand[LHSexpP1 - RHSexpP1]];
LHSexpP2 = -xi^2/2 + 2*(-((tau + sigmu*xi)^2)/(2*sigpi2) + xi^2/2);
RHSexpP2 = -(h/(2*sigpi2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h;
AssertZero["step09_p2_importance_second_moment", Simplify[(LHSexpP2 - RHSexpP2) /. {sigpi2 -> 2*sigmu^2 - h}]];
Wick4 = WickExpectation2D[dvar^2*tau^2, dvar, tau, mD, mt, Cdd, Cdt, Ctt];
Wick4Closed = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[Wick4 - Wick4Closed]];
