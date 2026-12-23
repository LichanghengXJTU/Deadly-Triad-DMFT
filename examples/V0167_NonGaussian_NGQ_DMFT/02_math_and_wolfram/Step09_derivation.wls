lhsGen = -((tauVal + sigmu*xiVal)^2)/(2*sigpi^2) + xiVal^2/2;
rhsGen = -((sigmu^2 - sigpi^2)/(2*sigpi^2))*(xiVal + (sigmu/(sigmu^2 - sigpi^2))*tauVal)^2 + tauVal^2/(2*(sigmu^2 - sigpi^2));
AssertZero["ngq_step09_general_log_rho_square", Simplify[lhsGen - rhsGen]];
lhsCan = (1/2)*xiVal^2 - (25/32)*(xiVal + tauVal)^2;
rhsCan = -(9/32)*(xiVal + (25/9)*tauVal)^2 + (25/18)*tauVal^2;
AssertZero["ngq_step09_canonical_9_32_identity", Expand[lhsCan - rhsCan]];
