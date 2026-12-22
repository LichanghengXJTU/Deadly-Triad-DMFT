UVec = {{kc1*rho1*d1}, {kc2*rho2*d2}};
VVec = {{ka1*rho1*d1*r1/sigpi^2}, {ka2*rho2*d2*r2/sigpi^2}};
Kmat = {{K11, K12}, {K21, K22}};
QwwMat = Tr[Dot[Transpose[UVec], Kmat, UVec]];
QppMat = Tr[Dot[Transpose[VVec], Kmat, VVec]];
QwpMat = Tr[Dot[Transpose[UVec], Kmat, VVec]];
QTogetherMat = QwwMat + QppMat + 2*QwpMat;
QRHS = kc1^2*rho1^2*d1^2*K11 + kc1*kc2*rho1*rho2*d1*d2*K12 + kc2*kc1*rho2*rho1*d2*d1*K21 + kc2^2*rho2^2*d2^2*K22 + ka1^2*rho1^2*d1^2*r1^2/sigpi^4*K11 + ka1*ka2*rho1*rho2*d1*d2*r1*r2/sigpi^4*K12 + ka2*ka1*rho2*rho1*d2*d1*r2*r1/sigpi^4*K21 + ka2^2*rho2^2*d2^2*r2^2/sigpi^4*K22 + 2*(kc1*ka1*rho1^2*d1^2*r1/sigpi^2*K11 + kc1*ka2*rho1*rho2*d1*d2*r2/sigpi^2*K12 + kc2*ka1*rho2*rho1*d2*d1*r1/sigpi^2*K21 + kc2*ka2*rho2^2*d2^2*r2/sigpi^2*K22);
AssertZero["ngq_step05_trace_Q_order_params", Simplify[QTogetherMat - QRHS]];
