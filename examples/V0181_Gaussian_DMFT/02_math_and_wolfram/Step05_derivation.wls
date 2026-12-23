DeclarePositive["Bn"];
DeclarePositive["gamma"];
HDD = {{hdd11, hdd12}, {hdd12, hdd22}};
HDt = {{hdt11, hdt12}, {hdt21, hdt22}};
Htt = {{htt11, htt12}, {htt12, htt22}};
HPP = {{hpp11, hpp12}, {hpp12, hpp22}};
HDP = {{hdp11, hdp12}, {hdp21, hdp22}};
HtP = {{htp11, htp12}, {htp21, htp22}};
KDD = Bn*HDD;
KDt = Bn*HDt;
Ktt = Bn*Htt;
KPP = Bn*HPP;
KDP = Bn*HDP;
KtP = Bn*HtP;
KtD = Transpose[KDt];
KPD = Transpose[KDP];
KPt = Transpose[KtP];
Fw = {{fw1}, {fw2}};
Fp = {{fp1}, {fp2}};
Fm = {{fm1}, {fm2}};
JD = -Fw;
JT = gamma*Fw;
JP = Fp + Fm;
termDD = Dot[Transpose[JD], KDD, JD][[1,1]];
termDt = Dot[Transpose[JD], KDt, JT][[1,1]];
termDP = Dot[Transpose[JD], KDP, JP][[1,1]];
termtD = Dot[Transpose[JT], KtD, JD][[1,1]];
termtt = Dot[Transpose[JT], Ktt, JT][[1,1]];
termtP = Dot[Transpose[JT], KtP, JP][[1,1]];
termPD = Dot[Transpose[JP], KPD, JD][[1,1]];
termPt = Dot[Transpose[JP], KPt, JT][[1,1]];
termPP = Dot[Transpose[JP], KPP, JP][[1,1]];
Scompact = -(1/2)*(termDD + termDt + termDP + termtD + termtt + termtP + termPD + termPt + termPP);
Qww = Dot[Fw, Transpose[Fw]];
Qwp = Dot[Fw, Transpose[Fp]];
Qpw = Dot[Fp, Transpose[Fw]];
Qwm = Dot[Fw, Transpose[Fm]];
Qmw = Dot[Fm, Transpose[Fw]];
Qpp = Dot[Fp, Transpose[Fp]];
Qpm = Dot[Fp, Transpose[Fm]];
Qmp = Dot[Fm, Transpose[Fp]];
Qmm = Dot[Fm, Transpose[Fm]];
cwD = -1;
cwT = gamma;
Sgrouped = -(Bn/2)*(
  cwD^2*Tr[Dot[HDD, Qww]]
  + cwD*cwT*(Tr[Dot[HDt, Qww]] + Tr[Dot[Transpose[HDt], Qww]])
  + cwT^2*Tr[Dot[Htt, Qww]]
  + cwD*(Tr[Dot[HDP, Qpw]] + Tr[Dot[HDP, Qmw]])
  + cwT*(Tr[Dot[HtP, Qpw]] + Tr[Dot[HtP, Qmw]])
  + cwD*(Tr[Dot[Transpose[HDP], Qwp]] + Tr[Dot[Transpose[HDP], Qwm]])
  + cwT*(Tr[Dot[Transpose[HtP], Qwp]] + Tr[Dot[Transpose[HtP], Qwm]])
  + Tr[Dot[HPP, Qpp]] + Tr[Dot[HPP, Qmp]] + Tr[Dot[HPP, Qpm]] + Tr[Dot[HPP, Qmm]]
);
AssertZero["step05_op_grouping_identity", Simplify[Scompact - Sgrouped]];
FwVec = {{kc*Gw1}, {kc*Gw2}};
FpVec = {{ka*Gp1}, {ka*Gp2}};
Qsum = Dot[FwVec + FpVec, Transpose[FwVec + FpVec]];
Qexplicit = {{
  kc^2*Gw1^2 + 2*kc*ka*Gw1*Gp1 + ka^2*Gp1^2,
  kc^2*Gw1*Gw2 + kc*ka*(Gw1*Gp2 + Gw2*Gp1) + ka^2*Gp1*Gp2
}, {
  kc^2*Gw1*Gw2 + kc*ka*(Gw1*Gp2 + Gw2*Gp1) + ka^2*Gp1*Gp2,
  kc^2*Gw2^2 + 2*kc*ka*Gw2*Gp2 + ka^2*Gp2^2
}};
AssertZero["step05_quadratic_multiplier_Q_blocks", Simplify[(Qsum[[1,1]] - Qexplicit[[1,1]]) + (Qsum[[1,2]] - Qexplicit[[1,2]]) + (Qsum[[2,1]] - Qexplicit[[2,1]]) + (Qsum[[2,2]] - Qexplicit[[2,2]])]];
