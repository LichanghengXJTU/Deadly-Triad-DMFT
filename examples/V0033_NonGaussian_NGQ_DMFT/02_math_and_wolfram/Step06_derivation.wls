qMat = {{2, 1}, {1, 3}};
qInv = Inverse[qMat];
lambda1 = qMat[[1,1]]*x1 + qMat[[1,2]]*x2;
lambda2 = qMat[[2,1]]*x1 + qMat[[2,2]]*x2;
spair = -(1/2)*(lambda1*(qInv[[1,1]]*lambda1 + qInv[[1,2]]*lambda2) + lambda2*(qInv[[2,1]]*lambda1 + qInv[[2,2]]*lambda2));
sac = lambda1*x1 + lambda2*x2;
straj = -(h1*x1 + h2*x2) + u1*xhat1 + u2*xhat2;
sga = (1/2)*(x1*(qMat[[1,1]]*x1 + qMat[[1,2]]*x2) + x2*(qMat[[2,1]]*x1 + qMat[[2,2]]*x2)) - (h1*x1 + h2*x2) + u1*xhat1 + u2*xhat2;
AssertZero["ngq_step06_weighted_three_part_split", Simplify[spair + sac + straj - sga]];
