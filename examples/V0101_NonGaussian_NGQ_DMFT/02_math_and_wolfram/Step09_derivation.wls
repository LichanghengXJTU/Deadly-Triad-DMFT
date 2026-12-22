DeclarePositive["Lval"];
DeclarePositive["epsmix"];
AssertZero["ngq_step09_mixture_global_bound", Simplify[(1/(1 - epsmix)) - Lval/((1 - epsmix)*Lval + epsmix) - epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix))]];
AssertZero["ngq_step09_canonical_4_3_product", Simplify[((1/(1 - epsmix))^4 /. {epsmix -> 1/4}) - (4/3)^4]];
