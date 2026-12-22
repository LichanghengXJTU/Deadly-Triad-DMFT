DeclarePositive["Lval"];
lhsBound = 1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix);
rhsBound = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[lhsBound - rhsBound]];
symCeiling = (1/(1 - epsmix))^4;
canonCeiling = symCeiling /. {epsmix -> 1/4};
targetCeiling = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Simplify[canonCeiling - targetCeiling]];
