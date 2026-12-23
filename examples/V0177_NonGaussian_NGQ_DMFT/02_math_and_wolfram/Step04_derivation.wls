DeclarePositive["gamma","rho"];
DeclarePositive["sigpi","Ndim"];
DeclarePositive["Mdim","Bbatch"];
DeclarePositive["etaw","etapi"];
J1 = -etaw*rho*Delta*hatw/(Bbatch*Sqrt[Ndim]);
J2 = hatDelta*w/Sqrt[Ndim];
J3 = -gamma*hatDelta*w/Sqrt[Ndim];
J4 = -etapi*Ftr*rho*Delta*R*hatpi/(Bbatch*Sqrt[Mdim]*sigpi^2);
J5 = hatTau*thetaPi/Sqrt[Mdim];
J6 = -hatTau*thetaMu/Sqrt[Mdim];
jvec = {{J1},{J2},{J3},{J4},{J5},{J6}};
Wmat = {{Kss,Kss,Ksp,0,0,0},{Kss,Kss,Ksp,0,0,0},{Ksp,Ksp,Kpp,0,0,0},{0,0,0,Kss,Kss,Kss},{0,0,0,Kss,Kss,Kss},{0,0,0,Kss,Kss,Kss}};
quad = Dot[Transpose[jvec], Wmat, jvec][[1,1]];
ScompactNG = SkinNG - (1/2)*quad;
SexplicitNG = SkinNG - (1/2)*(
 J1*J1*Kss + J1*J2*Kss + J1*J3*Ksp + J1*J4*0 + J1*J5*0 + J1*J6*0 +
 J2*J1*Kss + J2*J2*Kss + J2*J3*Ksp + J2*J4*0 + J2*J5*0 + J2*J6*0 +
 J3*J1*Ksp + J3*J2*Ksp + J3*J3*Kpp + J3*J4*0 + J3*J5*0 + J3*J6*0 +
 J4*J1*0 + J4*J2*0 + J4*J3*0 + J4*J4*Kss + J4*J5*Kss + J4*J6*Kss +
 J5*J1*0 + J5*J2*0 + J5*J3*0 + J5*J4*Kss + J5*J5*Kss + J5*J6*Kss +
 J6*J1*0 + J6*J2*0 + J6*J3*0 + J6*J4*Kss + J6*J5*Kss + J6*J6*Kss
);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
