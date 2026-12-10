DeclarePositive["sigpi", "sigmu"];
logrhoRatio = Log[sigmu/sigpi] - (tau + sigmu*xi)^2/(2*sigpi^2) + xi^2/2;
logrhoSquare = Log[sigmu/sigpi] - ((sigmu^2 - sigpi^2)/(2*sigpi^2))*(xi + sigmu*tau/(sigmu^2 - sigpi^2))^2 + tau^2/(2*(sigmu^2 - sigpi^2));
AssertZero["ngq_step09_general_log_rho_square", Simplify[Together[logrhoRatio - logrhoSquare]]];
canonLHS = (1/2)*xi^2 - (25/32)*(xi + tau)^2;
canonRHS = -(9/32)*(xi + (25/9)*tau)^2 + (25/18)*tau^2;
AssertZero["ngq_step09_canonical_9_32_identity", Expand[canonLHS - canonRHS]];
