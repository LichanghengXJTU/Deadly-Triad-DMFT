DeclarePositive["sigpi", "sigmu"];
sigpisq = sigpi^2;
sigmusq = sigmu^2;
lhsgeneral = -((tau + sigmu*xi)^2)/(2*sigpisq) + xi^2/2;
rhsgeneral = -((sigmusq - sigpisq)/(2*sigpisq))*(xi + (sigmu/(sigmusq - sigpisq))*tau)^2 + tau^2/(2*(sigmusq - sigpisq));
AssertZero["ngq_step09_general_log_rho_square", Simplify[Expand[lhsgeneral - rhsgeneral]]];
canonicalleft = (1/2)*xi^2 - (25/32)*(xi + tau)^2;
canonicalright = -(9/32)*(xi + (25/9)*tau)^2 + (25/18)*tau^2;
AssertZero["ngq_step09_canonical_9_32_identity", Simplify[Expand[canonicalleft - canonicalright]]];
