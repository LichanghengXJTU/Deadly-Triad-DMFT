exprP1Left = -xi^2/2 + (-((tau + sigmu*xi)^2/(2*sigpi^2)) + xi^2/2);
exprP1Right = -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2;
AssertZero["step09_p1_importance_mean", Simplify[exprP1Left - exprP1Right]];
exprP2Left = -xi^2/2 + 2*(-((tau + sigmu*xi)^2/(2*sigpi^2)) + xi^2/2);
exprP2Right = -(h/(2*sigpi^2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h;
AssertZero["step09_p2_importance_second_moment", Simplify[(exprP2Left - exprP2Right) /. {sigpi^2 -> 2*sigmu^2 - h}]];
wickDeg4 = WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt];
wickDirect = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[wickDeg4 - wickDirect]];
