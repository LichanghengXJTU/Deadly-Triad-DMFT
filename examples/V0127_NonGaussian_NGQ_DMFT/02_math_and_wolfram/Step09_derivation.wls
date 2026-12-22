DeclarePositive["Lval"];
DeclarePositive["epsmix"];
boundLhs = 1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix);
boundRhs = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Together[boundLhs - boundRhs]];
ceilingSym = (1/(1 - epsmix))^4;
canonicalCeiling = ceilingSym /. {epsmix -> 1/4};
canonicalRhs = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Simplify[canonicalCeiling - canonicalRhs]];
