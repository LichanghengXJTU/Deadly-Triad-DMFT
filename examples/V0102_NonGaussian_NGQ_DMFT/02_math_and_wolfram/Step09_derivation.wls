DeclarePositive["Lval"];
mixDiff = 1/(1 - epsmix) - Lval/((1 - epsmix)*Lval + epsmix);
mixRHS = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[mixDiff - mixRHS]];
prodCeil = ((1/(1 - epsmix))^4 /. {epsmix -> 1/4});
canon = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Simplify[prodCeil - canon]];
