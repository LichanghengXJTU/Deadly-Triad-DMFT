DeclarePositive["Lval", "epsmix"];
rhoMix = Lval/((1 - epsmix)*Lval + epsmix);
upperMix = 1/(1 - epsmix);
gapMix = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[upperMix - rhoMix - gapMix]];
prodCeilSym = (1/(1 - epsmix))^4;
prodCeilCanon = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Expand[(prodCeilSym /. {epsmix -> 1/4}) - prodCeilCanon]];
