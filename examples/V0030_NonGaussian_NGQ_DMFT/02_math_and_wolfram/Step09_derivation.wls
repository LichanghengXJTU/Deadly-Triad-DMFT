DeclarePositive["sigmapi", "sigmamu"];
delta = sigmamu^2 - sigmapi^2;
logrhoLhs = Log[sigmamu/sigmapi] + (1/2)*xi^2 - (sigmamu^2/(2*sigmapi^2))*(xi + tau/sigmamu)^2;
logrhoRhs = Log[sigmamu/sigmapi] - (delta/(2*sigmapi^2))*(xi + sigmamu*tau/delta)^2 + tau^2/(2*delta);
AssertZero["ngq_step09_general_log_rho_square", Simplify[logrhoLhs - logrhoRhs]];
canonLhs = (1/2)*xi^2 - (25/32)*(xi + tau)^2;
canonRhs = -(9/32)*(xi + (25/9)*tau)^2 + (25/18)*tau^2;
AssertZero["ngq_step09_canonical_9_32_identity", Expand[canonLhs - canonRhs]];
