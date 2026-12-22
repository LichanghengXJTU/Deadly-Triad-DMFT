DeclarePositive["Lval"];
diffLHS = 1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix);
diffRHS = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[diffLHS - diffRHS]];
prodSymbolic = (1/(1 - epsmix))^4;
prodCanonical = prodSymbolic /. {epsmix -> 1/4};
prodRHS = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Together[prodCanonical - prodRHS]];
