DeclarePositive["Lval", "epsmix"];
upper = 1/(1 - epsmix);
rho = Lval/((1 - epsmix)*Lval + epsmix);
gapLHS = Simplify[upper - rho];
gapRHS = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[gapLHS - gapRHS]];
prodCeilSub = (1/(1 - epsmix))^4 /. {epsmix -> 1/4};
prodCeilCanon = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Simplify[prodCeilSub - prodCeilCanon]];
