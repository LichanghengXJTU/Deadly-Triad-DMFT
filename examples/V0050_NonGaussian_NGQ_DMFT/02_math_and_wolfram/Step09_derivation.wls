DeclarePositive["sigpi", "sigmu", "tau", "xi"];
Delta = sigmu^2 - sigpi^2;
logRhoLHS = xi^2/2 - (tau + sigmu*xi)^2/(2*sigpi^2);
logRhoRHS = -(Delta/(2*sigpi^2))*(xi + (sigmu/Delta)*tau)^2 + tau^2/(2*Delta);
AssertZero["ngq_step09_general_log_rho_square", Together[logRhoLHS - logRhoRHS]];
canonLHS = (1/2)*xi^2 - (25/32)*(xi + tau)^2;
canonRHS = -(9/32)*(xi + (25/9)*tau)^2 + (25/18)*tau^2;
AssertZero["ngq_step09_canonical_9_32_identity", Expand[canonLHS - canonRHS]];
