DeclarePositive["Lval"];
rhoExpr = Lval/((1 - epsmix)*Lval + epsmix);
ubExpr = 1/(1 - epsmix);
gapExpr = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[ubExpr - rhoExpr - gapExpr]];
productCeil = (1/(1 - epsmix))^4;
canonicalCeil = productCeil /. {epsmix -> 1/4};
fourThirdsCeil = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Simplify[canonicalCeil - fourThirdsCeil]];
