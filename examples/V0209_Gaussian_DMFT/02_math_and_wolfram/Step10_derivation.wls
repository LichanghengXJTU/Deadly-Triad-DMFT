Lmat = {{1 - pull, pull}, {rate, 1 - rate}}; Vmat = {{v11, v12}, {v12, v22}}; Ddiag = {{d11, d12}, {d12, d22}}; Doff = {{o11, o12}, {o12, o22}}; Cxg = {{c11, c12}, {c21, c22}}; Dgg = (Ddiag + (Bbatch - 1)*Doff)/Bbatch; Umat = {{Lmat[[1, 1]], Lmat[[1, 2]], 1, 0}, {Lmat[[2, 1]], Lmat[[2, 2]], 0, 1}}; joint = {{Vmat[[1, 1]], Vmat[[1, 2]], Cxg[[1, 1]], Cxg[[1, 2]]}, {Vmat[[2, 1]], Vmat[[2, 2]], Cxg[[2, 1]], Cxg[[2, 2]]}, {Cxg[[1, 1]], Cxg[[2, 1]], Dgg[[1, 1]], Dgg[[1, 2]]}, {Cxg[[1, 2]], Cxg[[2, 2]], Dgg[[2, 1]], Dgg[[2, 2]]}}; PnextForm1 = Dot[Umat, joint, Transpose[Umat]]; PnextForm2 = Dot[Lmat, Vmat, Transpose[Lmat]] + Dot[Lmat, Cxg] + Transpose[Dot[Lmat, Cxg]] + Dgg; AssertZero["step10_batch_B_noise_equivalence", Simplify[PnextForm1 - PnextForm2]]; AssertZero["step10_noise_matrix_symmetry", Simplify[Transpose[PnextForm2] - PnextForm2]]; online = Dot[Lmat, Vmat, Transpose[Lmat]] + Dot[Lmat, Cxg] + Transpose[Dot[Lmat, Cxg]] + Ddiag; AssertZero["step10_online_B1_reduction", Simplify[(PnextForm2 /. {Bbatch -> 1}) - online]]; p1 = 1 - p0; cbar = p0*m0 + p1*m1; lhsTot = p0*(W0 + (m0 - cbar)^2) + p1*(W1 + (m1 - cbar)^2); rhsTot = p0*(W0 + m0^2) + p1*(W1 + m1^2) - cbar^2; AssertZero["step10_total_covariance_law", Simplify[lhsTot - rhsTot]]; PhiM = {{a11, a12, a13}, {a21, a22, a23}}; PsiM = {{b11, b12}, {b21, b22}}; Vab = {{g11, g12}, {g21, g22}}; Pab = Dot[Transpose[PhiM], Vab, PsiM]; AssertZero["step10_gram_frobenius_isometry", Simplify[Tr[Dot[Pab, Transpose[Pab]]] - Tr[Dot[Dot[PhiM, Transpose[PhiM]], Vab, Dot[PsiM, Transpose[PsiM]], Transpose[Vab]]]]];
auditL={{1-ep*lamX,ep*lamX},{em,1-em}};
auditP={{pxx,pxy},{pxy,pyy}};
auditJ={{jxx,jxy},{0,0}};
auditCross={{cx,0},{cy,0}};
auditG={{cg,0},{0,0}};
auditD=nn*auditCross-Dot[auditP,Transpose[auditJ]];
auditResidual=nn*auditG-Dot[auditJ,auditP,Transpose[auditJ]]+Dot[auditL,auditD]+Dot[Transpose[auditD],Transpose[auditL]];
auditA=auditL-IdentityMatrix[2]+auditJ;
auditFull=Dot[IdentityMatrix[2]+auditA,auditP,Transpose[IdentityMatrix[2]+auditA]]+auditResidual;
auditJoint=Dot[auditL,auditP,Transpose[auditL]]+nn*(Dot[auditL,auditCross]+Dot[Transpose[auditCross],Transpose[auditL]]+auditG);
AssertZero["response_residual_cross_blocks",Simplify[auditFull-auditJoint]];
AssertZero["old_tracking_no_stochastic_feedback",Simplify[auditFull[[2,2]]-(em^2*pxx+2*em*(1-em)*pxy+(1-em)^2*pyy)]];
scoreLog=-(actionR-muBar-shiftH*muDir)^2/(2*sigMuA^2);
scoreLoc=(actionR-muBar)*muDir/sigMuA^2;
AssertZero["behavior_action_score",Simplify[(D[scoreLog,shiftH]/.shiftH->0)-scoreLoc]];
statA=qa+shiftH*dqa;
statB=qb+shiftH*dqb;
statQ=statB/(statA+statB);
statP={{1-statA,statA},{statB,1-statB}};
statVec={{statQ},{1-statQ}};
statV0=statVec/.shiftH->0;
statP0=statP/.shiftH->0;
statDq=D[statQ,shiftH];
statDv={{statDq},{-statDq}}/.shiftH->0;
statCheck=Dot[IdentityMatrix[2]-Transpose[statP0]+{{1/2,1/2},{1/2,1/2}},statDv]-Dot[{{-dqa,dqb},{dqa,-dqb}},statV0];
AssertZero["stationary_direction",Simplify[statCheck]];

responseQ=qr+shiftH*dqr;
scoreBatch=dqr/qr+scoreLoc;

responseEdge=responseQ*(mr+shiftH*mr*scoreLoc)*transitionR;
responseEdge0=responseEdge/.shiftH->0;
responseFull=(gr+shiftH*dgr)*responseEdge;
AssertZero["conditional_sampling_response",Simplify[(D[responseFull,shiftH]/.shiftH->0)-responseEdge0*(dgr+gr*scoreBatch)]];

exactRatio=(dr+shiftH*ddr)/statQ;
dExactRatio=D[exactRatio,shiftH];
AssertZero["exact_occupancy_ratio_direction",Simplify[dExactRatio-(ddr-exactRatio*statDq)/statQ]];

condI=probR*giA+(1-probR)*giB;
condK=probR*gkA+(1-probR)*gkB;
condDiag=probR*giA*gkA+(1-probR)*giB*gkB;
condOff=probR^2*giA*gkA+probR*(1-probR)*(giA*gkB+giB*gkA)+(1-probR)^2*giB*gkB;
AssertZero["conditional_pair_product",Expand[condOff-condI*condK]];
condBatch=(Bbatch*condDiag+Bbatch*(Bbatch-1)*condOff)/Bbatch^2;
AssertZero["conditional_batch_average",Simplify[condBatch-(condDiag-condI*condK)/Bbatch-condI*condK]];
