lhsGeneral = xi^2/2 - (tau + sigmu*xi)^2/(2*sigpi^2);
rhsGeneral = -((sigmu^2 - sigpi^2)/(2*sigpi^2))*(xi + sigmu*tau/(sigmu^2 - sigpi^2))^2 + tau^2/(2*(sigmu^2 - sigpi^2));
AssertZero["ngq_step09_general_log_rho_square", Simplify[lhsGeneral - rhsGeneral]];
lhsCanonical = xi^2/2 - (25/32)*(xi + tau)^2;
rhsCanonical = -(9/32)*(xi + 25*tau/9)^2 + 25*tau^2/18;
AssertZero["ngq_step09_canonical_9_32_identity", Simplify[lhsCanonical - rhsCanonical]];
