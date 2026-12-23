exprGeneralLog = -((tau + sigmu*xi)^2)/(2*sigpi^2) + xi^2/2;
exprSquare = -((sigmu^2 - sigpi^2)/(2*sigpi^2))*(xi + (sigmu/(sigmu^2 - sigpi^2))*tau)^2 + tau^2/(2*(sigmu^2 - sigpi^2));
AssertZero["ngq_step09_general_log_rho_square", Simplify[exprGeneralLog - exprSquare]];
exprCanonicalLog = (1/2)*xi^2 - (25/32)*(xi + tau)^2;
exprCanonicalSquare = -(9/32)*(xi + (25/9)*tau)^2 + (25/18)*tau^2;
AssertZero["ngq_step09_canonical_9_32_identity", Simplify[exprCanonicalLog - exprCanonicalSquare]];
