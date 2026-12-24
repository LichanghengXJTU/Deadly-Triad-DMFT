DeclarePositive["Bbatch"];
Kphi = {{kphi11,kphi12,kphi13},{kphi12,kphi22,kphi23},{kphi13,kphi23,kphi33}};
Kpsi = {{kpsi11,kpsi12,kpsi13},{kpsi12,kpsi22,kpsi23},{kpsi13,kpsi23,kpsi33}};
Aphi = {{Dhat1*invSqrtN,0},{(Dhat2-gamma*Dhat1)*invSqrtN,0},{-gamma*Dhat2*invSqrtN,0}};
Bphi = {{-cw*feta1*rho1*Del1,0},{-cw*feta2*rho2*Del2,0},{0,0}};
Apsi = {{(Rhat1+tauhat1)*invSqrtM,-tauhat1*invSqrtM,-fhatstart1*invSqrtM},
        {(Rhat2+tauhat2)*invSqrtM,-tauhat2*invSqrtM,-fhatsucc1*invSqrtM},
        {0,0,-fhatsucc2*invSqrtM}};
Feta1 = intr2 + gamma*rho1*feta1-feta2;
Feta2 = intr3 + gamma*rho2*feta2-feta3;
Bpsi = {{-cpi*rho1*Del1*R1*invSigpi2,0,0},
        {-cpi*rho2*Del2*R2*invSigpi2,0,-ceta*Feta1},
        {0,0,-ceta*Feta2}};
Hphi = {{hphi11, hphi12}, {hphi12, hphi22}};
hphi = Hphi;
Uphi = {{uphi11, uphi12}, {uphi21, uphi22}};
uphi = Uphi;
Dphi = {{dphi11, dphi12}, {dphi12, dphi22}};
LamHphi = {{lHp11, lHp12}, {lHp12, lHp22}};
LamUphi = {{lUp11, lUp12}, {lUp21, lUp22}};
LamQphi = {{lQp11, lQp12}, {lQp12, lQp22}};
Hpsi = {{hpsi11, hpsi12, hpsi13}, {hpsi12, hpsi22, hpsi23}, {hpsi13, hpsi23, hpsi33}};
hpsi = Hpsi;
Upsi = {{upsi11, upsi12, upsi13}, {upsi21, upsi22, upsi23}, {upsi31, upsi32, upsi33}};
upsi = Upsi;
Dpsi = {{dpsi11, dpsi12, dpsi13}, {dpsi12, dpsi22, dpsi23}, {dpsi13, dpsi23, dpsi33}};
LamHpsi = {{lHps11, lHps12, lHps13}, {lHps12, lHps22, lHps23}, {lHps13, lHps23, lHps33}};
LamUpsi = {{lUps11, lUps12, lUps13}, {lUps21, lUps22, lUps23}, {lUps31, lUps32, lUps33}};
LamQpsi = {{lQps11, lQps12, lQps13}, {lQps12, lQps22, lQps23}, {lQps13, lQps23, lQps33}};
CaaPhi = Dot[Transpose[Aphi], Kphi, Aphi];
CabPhi = Dot[Transpose[Aphi], Kphi, Bphi];
CbaPhi = Dot[Transpose[Bphi], Kphi, Aphi];
CbbPhi = Dot[Transpose[Bphi], Kphi, Bphi];
CaaPsi = Dot[Transpose[Apsi], Kpsi, Apsi];
CabPsi = Dot[Transpose[Apsi], Kpsi, Bpsi];
CbaPsi = Dot[Transpose[Bpsi], Kpsi, Apsi];
CbbPsi = Dot[Transpose[Bpsi], Kpsi, Bpsi];
Qphi = CbbPhi/Bbatch;
Qpsi = CbbPsi/Bbatch;
Spair = Bbatch*((1/2)*Tr[Dot[Transpose[LamHphi], Hphi]] + Tr[Dot[Transpose[LamUphi], Uphi]] + (1/2)*Tr[Dot[Transpose[LamQphi], Qphi]] + (1/2)*Tr[Dot[Transpose[LamHpsi], Hpsi]] + Tr[Dot[Transpose[LamUpsi], Upsi]] + (1/2)*Tr[Dot[Transpose[LamQpsi], Qpsi]]);
SAC = -Bbatch*((1/2)*Tr[Dot[Transpose[LamHphi], hphi]] + Tr[Dot[Transpose[LamUphi], uphi]] + (1/2)*Tr[Dot[Transpose[Qphi], Dphi]] + (1/2)*Tr[Dot[Transpose[LamHpsi], hpsi]] + Tr[Dot[Transpose[LamUpsi], upsi]] + (1/2)*Tr[Dot[Transpose[Qpsi], Dpsi]]);
StrajSum = -((1/2)*Tr[Dot[Transpose[Hphi], CaaPhi]] + Tr[Dot[Transpose[Uphi], CbaPhi]] + (1/2)*Tr[Dot[Transpose[LamQphi], CbbPhi]] + (1/2)*Tr[Dot[Transpose[Hpsi], CaaPsi]] + Tr[Dot[Transpose[Upsi], CbaPsi]] + (1/2)*Tr[Dot[Transpose[LamQpsi], CbbPsi]]);
SGA = -(1/2)*(Tr[Dot[Transpose[Hphi], CaaPhi]] + Tr[Dot[Transpose[Uphi], CbaPhi]] + Tr[Dot[Uphi, CabPhi]] + Tr[Dot[Transpose[Dphi], CbbPhi]] + Tr[Dot[Transpose[Hpsi], CaaPsi]] + Tr[Dot[Transpose[Upsi], CbaPsi]] + Tr[Dot[Upsi, CabPsi]] + Tr[Dot[Transpose[Dpsi], CbbPsi]]);
Stot = Spair + SAC + StrajSum;
AssertZero["step06_macro_three_part_cancellation", Simplify[Stot - SGA]];
