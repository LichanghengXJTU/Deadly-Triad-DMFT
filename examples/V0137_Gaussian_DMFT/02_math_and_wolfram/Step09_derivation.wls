expL1 = -xi^2/2 + (-((tau + sigmu*xi)^2/(2*sigpi^2)) + xi^2/2);
expR1 = -(1/2)*((sigmu/sigpi)*(xi + tau/sigmu))^2;
AssertZero["step09_p1_importance_mean", Simplify[expL1 - expR1]];

expL2 = -xi^2/2 + 2*(-((tau + sigmu*xi)^2/(2*sigpi^2)) + xi^2/2);
expR2 = -(h/(2*sigpi^2))*(xi + (2*sigmu/h)*tau)^2 + tau^2/h;
expL2h = expL2 /. {sigpi^2 -> 2*sigmu^2 - h, 1/sigpi^2 -> 1/(2*sigmu^2 - h)};
expR2h = expR2 /. {sigpi^2 -> 2*sigmu^2 - h, 1/sigpi^2 -> 1/(2*sigmu^2 - h)};
AssertZero["step09_p2_importance_second_moment", Simplify[expL2h - expR2h]];

wickL = WickExpectation2D[Delta^2*tau^2, Delta, tau, mD, mt, Cdd, Cdt, Ctt];
wickR = (mD^2 + Cdd)*(mt^2 + Ctt) + 4*mD*mt*Cdt + 2*Cdt^2;
AssertZero["step09_wick_2d_deg4", Simplify[wickL - wickR]];
