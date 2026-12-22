meanLHS = omega*(z1 + dz1) + (1 - omega)*(z2 + dz2);
meanRHS = (omega*z1 + (1 - omega)*z2) + (omega*dz1 + (1 - omega)*dz2);
AssertZero["ngq_step10_frechet_mean_evolution", Expand[meanLHS - meanRHS]];
cng = WickExpectation2D[x*y, x, y, 0, 0, szz, cxy, sdd];
cngT = WickExpectation2D[y*x, y, x, 0, 0, sdd, cxy, szz];
covLHS = WickExpectation2D[(x + y)^2, x, y, 0, 0, szz, cxy, sdd];
covRHS = szz + cng + cngT + sdd;
AssertZero["ngq_step10_frechet_cov_evolution", Simplify[covLHS - covRHS]];
