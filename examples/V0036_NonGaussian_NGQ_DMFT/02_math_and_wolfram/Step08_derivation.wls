Hmat = {{Hdd, Hdt}, {Hdt, Htt}};
uVec = {{uD}, {utau}};
quadLHS = Dot[Transpose[uVec], Inverse[Hmat], uVec][[1, 1]];
quadRHS = (Htt*uD^2 - 2*Hdt*uD*utau + Hdd*utau^2)/Det[Hmat];
AssertZero["ngq_step08_conditional_hst", Simplify[Together[quadLHS - quadRHS]]];
w3 = 1 - w1 - w2;
W1 = w1*p11 + w2*p12 + w3*p13;
W2 = w1*(1 - p11) + w2*(1 - p12) + w3*(1 - p13);
AssertZero["ngq_step08_functional_pushforward_mass", Simplify[W1 + W2 - 1]];
