Imat = {{1, 0}, {0, 1}};
Pmat = {{p11, p12}, {p12, p22}};
Amat = {{a11, a12}, {a21, a22}};
Q1mat = {{q11, q12}, {q12, q22}};
bbT = {{b11, b12}, {b12, b22}};
PnextForm1 = Pmat + Dot[Pmat, Transpose[Amat]] + Dot[Amat, Transpose[Pmat]] + (1/Bbatch)*(Q1mat - bbT) + ((Bbatch - 1)/Bbatch)*Dot[Amat, Pmat, Transpose[Amat]];
PnextForm2 = Dot[Imat + Amat, Pmat, Transpose[Imat + Amat]] + (1/Bbatch)*(Q1mat - bbT - Dot[Amat, Pmat, Transpose[Amat]]);
AssertZero["step10_batch_B_noise_equivalence", Simplify[PnextForm1 - PnextForm2]];
AssertZero["step10_noise_matrix_symmetry", Simplify[Transpose[PnextForm2] - PnextForm2]];
B1limit = Pmat + Dot[Pmat, Transpose[Amat]] + Dot[Amat, Pmat] + Q1mat - bbT;
AssertZero["step10_online_B1_reduction", Simplify[(PnextForm2 /. {Bbatch -> 1}) - B1limit]];
Lcov = p0*(W0 + (m0 - cbar)^2) + p1*(W1 + (m1 - cbar)^2);
Rcov = p0*(W0 + m0^2) + p1*(W1 + m1^2) - cbar^2;
AssertZero["step10_total_covariance_law", Simplify[(Lcov - Rcov) /. {p1 -> 1 - p0, cbar -> p0*m0 + (1 - p0)*m1}]];
PhiM = {{f11, f12}, {f21, f22}};
Vab = {{v11, v12}, {v21, v22}};
PsiM = {{u1}, {u2}};
Pab = Dot[Transpose[PhiM], Vab, PsiM];
AssertZero["step10_gram_frobenius_isometry", Simplify[Tr[Dot[Pab, Transpose[Pab]]] - Tr[Dot[Dot[PhiM, Transpose[PhiM]], Vab, Dot[PsiM, Transpose[PsiM]], Transpose[Vab]]]]]
