DeclarePositive["Ndim", "Mdim", "Bbatch", "gamma", "sigpi2"];
wA = {{wA1}, {wA2}};
whatA = {{whatA1}, {whatA2}};
thpA = {{thpA1}, {thpA2}};
thmA = {{thmA1}, {thmA2}};
thatpA = {{thatpA1}, {thatpA2}};
wB = {{wB1}, {wB2}};
whatB = {{whatB1}, {whatB2}};
thpB = {{thpB1}, {thpB2}};
thmB = {{thmB1}, {thmB2}};
thatpB = {{thatpB1}, {thatpB2}};
V1A = (ii/Sqrt[Ndim])*DeltaHatA*wA;
V2A = -(ii*etaW/(Bbatch*Sqrt[Ndim]))*FcurA*rhoA*DeltaA*whatA;
V3A = -(ii*gamma/Sqrt[Ndim])*DeltaHatA*wA;
V4A = (ii/Sqrt[Mdim])*tauHatA*thpA;
V5A = -(ii/Sqrt[Mdim])*tauHatA*thmA;
V6A = -(ii*etaPi/(Bbatch*Sqrt[Mdim]))*k0A*rhoA*DeltaA*RactA*(1/sigpi2)*thatpA;
V1B = (ii/Sqrt[Ndim])*DeltaHatB*wB;
V2B = -(ii*etaW/(Bbatch*Sqrt[Ndim]))*FcurB*rhoB*DeltaB*whatB;
V3B = -(ii*gamma/Sqrt[Ndim])*DeltaHatB*wB;
V4B = (ii/Sqrt[Mdim])*tauHatB*thpB;
V5B = -(ii/Sqrt[Mdim])*tauHatB*thmB;
V6B = -(ii*etaPi/(Bbatch*Sqrt[Mdim]))*k0B*rhoB*DeltaB*RactB*(1/sigpi2)*thatpB;
Jphia = V1A + V2A;
Jphpa = V3A;
Jpsia = V4A + V5A + V6A;
Jphib = V1B + V2B;
Jphpb = V3B;
Jpsib = V4B + V5B + V6B;
Kcross = 0;
Qcompact = Dot[Transpose[Jphia], Jphib][[1, 1]]*Kss + Dot[Transpose[Jphia], Jphpb][[1, 1]]*Ksp + Dot[Transpose[Jphpa], Jphib][[1, 1]]*Kps + Dot[Transpose[Jphpa], Jphpb][[1, 1]]*Kpp + Dot[Transpose[Jpsia], Jpsib][[1, 1]]*Kss;
ScompactNG = SkinN - (1/2)*Qcompact;
SexplicitNG = SkinN - (1/2)*(
Dot[Transpose[V1A], V1B][[1, 1]]*Kss
+ Dot[Transpose[V1A], V2B][[1, 1]]*Kss
+ Dot[Transpose[V1A], V3B][[1, 1]]*Ksp
+ Dot[Transpose[V2A], V1B][[1, 1]]*Kss
+ Dot[Transpose[V2A], V2B][[1, 1]]*Kss
+ Dot[Transpose[V2A], V3B][[1, 1]]*Ksp
+ Dot[Transpose[V3A], V1B][[1, 1]]*Kps
+ Dot[Transpose[V3A], V2B][[1, 1]]*Kps
+ Dot[Transpose[V3A], V3B][[1, 1]]*Kpp
+ Dot[Transpose[V4A], V4B][[1, 1]]*Kss
+ Dot[Transpose[V4A], V5B][[1, 1]]*Kss
+ Dot[Transpose[V4A], V6B][[1, 1]]*Kss
+ Dot[Transpose[V5A], V4B][[1, 1]]*Kss
+ Dot[Transpose[V5A], V5B][[1, 1]]*Kss
+ Dot[Transpose[V5A], V6B][[1, 1]]*Kss
+ Dot[Transpose[V6A], V4B][[1, 1]]*Kss
+ Dot[Transpose[V6A], V5B][[1, 1]]*Kss
+ Dot[Transpose[V6A], V6B][[1, 1]]*Kss
+ Dot[Transpose[V1A], V4B][[1, 1]]*Kcross
+ Dot[Transpose[V1A], V5B][[1, 1]]*Kcross
+ Dot[Transpose[V1A], V6B][[1, 1]]*Kcross
+ Dot[Transpose[V2A], V4B][[1, 1]]*Kcross
+ Dot[Transpose[V2A], V5B][[1, 1]]*Kcross
+ Dot[Transpose[V2A], V6B][[1, 1]]*Kcross
+ Dot[Transpose[V3A], V4B][[1, 1]]*Kcross
+ Dot[Transpose[V3A], V5B][[1, 1]]*Kcross
+ Dot[Transpose[V3A], V6B][[1, 1]]*Kcross
+ Dot[Transpose[V4A], V1B][[1, 1]]*Kcross
+ Dot[Transpose[V4A], V2B][[1, 1]]*Kcross
+ Dot[Transpose[V4A], V3B][[1, 1]]*Kcross
+ Dot[Transpose[V5A], V1B][[1, 1]]*Kcross
+ Dot[Transpose[V5A], V2B][[1, 1]]*Kcross
+ Dot[Transpose[V5A], V3B][[1, 1]]*Kcross
+ Dot[Transpose[V6A], V1B][[1, 1]]*Kcross
+ Dot[Transpose[V6A], V2B][[1, 1]]*Kcross
+ Dot[Transpose[V6A], V3B][[1, 1]]*Kcross
);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
