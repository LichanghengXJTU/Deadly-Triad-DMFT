DeclarePositive["Lval"];
boundLHS = 1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix);
boundRHS = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[boundLHS - boundRHS]];
prodCeiling = (1/(1 - epsmix))^4;
prodCanonical = prodCeiling /. {epsmix -> 1/4};
AssertZero["ngq_step09_canonical_4_3_product", Simplify[prodCanonical - (4/3)^4]];
