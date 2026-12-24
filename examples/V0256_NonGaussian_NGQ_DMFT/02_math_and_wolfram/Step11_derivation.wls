om1 = 1/(1 + rF1^2 + rc1^2);om2 = 1/(1 + rF2^2 + rc2^2);Zom = om1 + om2;w1 = om1/Zom;w2 = om2/Zom;AssertZero["ngq_step11_cramer_weight_norm", Simplify[(w1 + w2) - 1]];PhiM = {{a11, a12, a13}, {a21, a22, a23}};PsiM = {{b11, b12}, {b21, b22}};M1 = {{m11, m12}, {m21, m22}};M2 = {{n11, n12}, {n21, n22}};P1 = Dot[Transpose[PhiM], M1, PsiM];P2 = Dot[Transpose[PhiM], M2, PsiM];AssertZero["ngq_step11_rect_gram_frobenius_isometry", Simplify[Tr[Dot[P1, Transpose[P2]]] - Tr[Dot[Dot[PhiM, Transpose[PhiM]], M1, Dot[PsiM, Transpose[PsiM]], Transpose[M2]]]]];
xMean=oldProb*xVal+(1-oldProb)*yVal;
yMean=newProb*(xVal+dxVal)+(1-newProb)*(yVal+dyVal);
AssertZero["next_observation_weight",Expand[yMean-xMean-oldProb*dxVal-(1-oldProb)*dyVal-(newProb-oldProb)*(xVal+dxVal-yVal-dyVal)]];
AssertZero["bessel_observation",Expand[1-(newProb^2+(1-newProb)^2)-2*newProb*(1-newProb)]];
