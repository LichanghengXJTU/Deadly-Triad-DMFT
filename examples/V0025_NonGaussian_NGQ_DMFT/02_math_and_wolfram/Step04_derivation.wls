Jvec = {{J1, J2, J3, J4, J5, J6}};
Jcol = {{J1}, {J2}, {J3}, {J4}, {J5}, {J6}};
Kmat = {{K11, K12, K13, K14, K15, K16}, {K12, K22, K23, K24, K25, K26}, {K13, K23, K33, K34, K35, K36}, {K14, K24, K34, K44, K45, K46}, {K15, K25, K35, K45, K55, K56}, {K16, K26, K36, K46, K56, K66}};
ScompactNG = -(1/2)*Dot[Jvec, Kmat, Jcol];
SexplicitNG = -(1/2)*(J1*J1*K11 + J1*J2*K12 + J1*J3*K13 + J1*J4*K14 + J1*J5*K15 + J1*J6*K16 + J2*J1*K12 + J2*J2*K22 + J2*J3*K23 + J2*J4*K24 + J2*J5*K25 + J2*J6*K26 + J3*J1*K13 + J3*J2*K23 + J3*J3*K33 + J3*J4*K34 + J3*J5*K35 + J3*J6*K36 + J4*J1*K14 + J4*J2*K24 + J4*J3*K34 + J4*J4*K44 + J4*J5*K45 + J4*J6*K46 + J5*J1*K15 + J5*J2*K25 + J5*J3*K35 + J5*J4*K45 + J5*J5*K55 + J5*J6*K56 + J6*J1*K16 + J6*J2*K26 + J6*J3*K36 + J6*J4*K46 + J6*J5*K56 + J6*J6*K66);
AssertZero["ngq_step04_trace_modulated_36terms", Simplify[ScompactNG - SexplicitNG]];
