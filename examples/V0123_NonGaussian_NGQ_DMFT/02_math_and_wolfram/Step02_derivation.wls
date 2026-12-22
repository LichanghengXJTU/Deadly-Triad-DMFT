DeclarePositive["Femp", "rhoImportance", "DeltaTD", "Ract", "sigpi", "iNext", "gamK", "rhoK", "Fcur"];
forceVecFactorized = {{Femp*(rhoImportance*DeltaTD)}, {1*(rhoImportance*DeltaTD*Ract/(sigpi^2))}};
forceVecBase = {{rhoImportance*DeltaTD}, {rhoImportance*DeltaTD*Ract/(sigpi^2)}};
weightMatrix = {{Femp, 0}, {0, 1}};
weightedForce = Dot[weightMatrix, forceVecBase];
AssertZero["ngq_step02_trace_force_factorization", Simplify[weightedForce[[1, 1]] - forceVecFactorized[[1, 1]] + weightedForce[[2, 1]] - forceVecFactorized[[2, 1]]]];
kestenSquare = (iNext + gamK*rhoK*Fcur)^2;
kestenExpanded = iNext^2 + 2*iNext*gamK*rhoK*Fcur + gamK^2*rhoK^2*Fcur^2;
AssertZero["ngq_step02_kesten_recursion_step", Expand[kestenSquare - kestenExpanded]];
