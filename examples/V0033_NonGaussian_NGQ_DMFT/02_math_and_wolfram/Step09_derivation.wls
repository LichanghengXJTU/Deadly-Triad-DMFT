DeclarePositive["sigmamu", "sigmapi"];
rhoLogOriginal = Log[sigmamu/sigmapi] + (1/2)*xi^2 - (sigmamu*xi + tau)^2/(2*sigmapi^2);
rhoLogCompleted = Log[sigmamu/sigmapi] - ((sigmamu^2 - sigmapi^2)/(2*sigmapi^2))*(xi + sigmamu*tau/(sigmamu^2 - sigmapi^2))^2 + tau^2/(2*(sigmamu^2 - sigmapi^2));
AssertZero["ngq_step09_general_log_rho_square", Simplify[Together[rhoLogOriginal - rhoLogCompleted]]];
canonicalLeft = (1/2)*xi^2 - (25/32)*(xi + tau)^2;
canonicalRight = -(9/32)*(xi + (25/9)*tau)^2 + (25/18)*tau^2;
AssertZero["ngq_step09_canonical_9_32_identity", Expand[canonicalLeft - canonicalRight]];
