DeclarePositive["sigpi", "sigmu"];
sigdel = sigmu^2 - sigpi^2;
lhsGeneral = -(tau + sigmu*xi)^2/(2*sigpi^2) + xi^2/2;
rhsGeneral = -(sigdel/(2*sigpi^2))*(xi + (sigmu/sigdel)*tau)^2 + tau^2/(2*sigdel);
AssertZero["ngq_step09_general_log_rho_square", Simplify[lhsGeneral - rhsGeneral]];
lhsCanon = (1/2)*xi^2 - (25/32)*(xi + tau)^2;
rhsCanon = -(9/32)*(xi + (25/9)*tau)^2 + (25/18)*tau^2;
AssertZero["ngq_step09_canonical_9_32_identity", Expand[lhsCanon - rhsCanon]];
