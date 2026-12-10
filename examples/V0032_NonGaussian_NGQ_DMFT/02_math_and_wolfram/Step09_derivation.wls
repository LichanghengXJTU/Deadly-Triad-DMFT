logRho = Log[sigmu/sigpi] + xi^2/2 - (sigmu*xi + tau)^2/(2*sigpi^2);
completedRho = Log[sigmu/sigpi] + tau^2/(2*(sigmu^2 - sigpi^2)) - (sigmu^2 - sigpi^2)/(2*sigpi^2)*(xi + sigmu*tau/(sigmu^2 - sigpi^2))^2;
AssertZero["ngq_step09_general_log_rho_square", FullSimplify[logRho - completedRho]];
canonicalLHS = (1/2)*xi^2 - (25/32)*(xi + tau)^2;
canonicalRHS = -(9/32)*(xi + (25/9)*tau)^2 + (25/18)*tau^2;
AssertZero["ngq_step09_canonical_9_32_identity", Expand[canonicalLHS - canonicalRHS]];
