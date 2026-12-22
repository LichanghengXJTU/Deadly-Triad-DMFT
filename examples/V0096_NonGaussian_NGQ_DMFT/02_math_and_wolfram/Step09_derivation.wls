DeclarePositive["Lval"];
DeclarePositive["epsmix"];
boundGap = (1/(1 - epsmix)) - Lval/((1 - epsmix)*Lval + epsmix);
boundGapAlt = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[boundGap - boundGapAlt]];
prodCeiling = (1/(1 - epsmix))^4;
canonicalCeiling = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Simplify[(prodCeiling /. {epsmix -> 1/4}) - canonicalCeiling]];
