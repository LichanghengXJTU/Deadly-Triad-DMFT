DeclarePositive["Lval", "epsmix"];
rhoUpper = 1/(1 - epsmix);
rhoMix = Lval/((1 - epsmix)*Lval + epsmix);
rhoGap = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[(rhoUpper - rhoMix) - rhoGap]];
prodUpper = (1/(1 - epsmix))^4;
prodCanonical = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Simplify[(prodUpper /. {epsmix -> 1/4}) - prodCanonical]];
