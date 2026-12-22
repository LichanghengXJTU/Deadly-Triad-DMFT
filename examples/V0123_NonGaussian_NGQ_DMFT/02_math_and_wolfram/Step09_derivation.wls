DeclarePositive["Lval"];
mixRatio = Lval/((1 - epsmix)*Lval + epsmix);
mixIdentityLHS = 1/(1 - epsmix) - mixRatio;
mixIdentityRHS = epsmix/((1 - epsmix)*((1 - epsmix)*Lval + epsmix));
AssertZero["ngq_step09_mixture_global_bound", Simplify[mixIdentityLHS - mixIdentityRHS]];
prodCeilingSymbolic = (1/(1 - epsmix))^4;
prodCeilingCanonical = (4/3)^4;
AssertZero["ngq_step09_canonical_4_3_product", Simplify[(prodCeilingSymbolic /. {epsmix -> 1/4}) - prodCeilingCanonical]];
