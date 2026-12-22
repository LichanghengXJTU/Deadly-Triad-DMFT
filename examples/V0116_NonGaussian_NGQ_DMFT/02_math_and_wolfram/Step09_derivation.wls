DeclarePositive["Lval"];
gapExpr = 1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix);
gapTarget = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[gapExpr - gapTarget]];
prodCeiling = (1/(1 - epsmix))^4;
canonicalCeiling = prodCeiling /. {epsmix -> 1/4};
canonicalTarget = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Simplify[canonicalCeiling - canonicalTarget]];
