DeclarePositive["Lval"];
DeclarePositive["epsmix"];
lhsMix = 1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix);
rhsMix = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[lhsMix - rhsMix]];
canonLHS = (1/(1 - epsmix))^4 /. {epsmix -> 1/4};
canonRHS = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Simplify[canonLHS - canonRHS]];
