K4 = {{hDD, hDt, uWD, uPD}, {hDt, htt, uWt, uPt}, {0, 0, qww, qwp}, {0, 0, qwp, qpp}};
Jcur = {{jD}, {jt}, {Fw}, {Fpi}};
Scompact = -(1/2)*Dot[Transpose[Jcur], K4, Jcur][[1, 1]];
Sgrouped = -(1/2)*(hDD*jD^2 + 2*hDt*jD*jt + htt*jt^2 + qww*Fw^2 + 2*qwp*Fw*Fpi + qpp*Fpi^2 + uWD*jD*Fw + uPD*jD*Fpi + uWt*jt*Fw + uPt*jt*Fpi);
AssertZero["step05_op_grouping_identity", Expand[Scompact - Sgrouped]];
Spre = -(1/2)*(cww*Fw^2 + cpp*Fpi^2 + cee*Feta^2 + 2*cwp*Fw*Fpi + 2*cwe*Fw*Feta + 2*cpe*Fpi*Feta);
Slhs = Spre /. {Fw -> kc*Gw, Fpi -> ka*Gpi, Feta -> epsf};
Srhs = -(1/2)*(cww*kc^2*Gw^2 + cpp*ka^2*Gpi^2 + cee*epsf^2 + 2*cwp*kc*ka*Gw*Gpi + 2*cwe*kc*Gw*epsf + 2*cpe*ka*Gpi*epsf);
AssertZero["step05_quadratic_multiplier_Q_blocks", Expand[Slhs - Srhs]];
