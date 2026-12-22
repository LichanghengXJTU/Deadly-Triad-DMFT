Jvec = {{GD}, {Gnext}, {Fw}, {Fpi}};
Kblock = {{HDD, HDnext, UwD, UpiD}, {HDnext, Hnextnext, Uwnext, Upinext}, {UwD, Uwnext, Qww, Qwpi}, {UpiD, Upinext, Qwpi, Qpipi}};
Scompact = -(1/2)*Dot[Transpose[Jvec], Kblock, Jvec][[1, 1]];
Sgrouped = -(1/2)*(HDD*GD^2 + 2*HDnext*GD*Gnext + Hnextnext*Gnext^2 + 2*UwD*GD*Fw + 2*Uwnext*Gnext*Fw + 2*UpiD*GD*Fpi + 2*Upinext*Gnext*Fpi + Qww*Fw^2 + 2*Qwpi*Fw*Fpi + Qpipi*Fpi^2);
AssertZero["step05_op_grouping_identity", Simplify[Scompact - Sgrouped]];
Qform = Qww*Fw^2 + 2*Qwpi*Fw*Fpi + Qpipi*Fpi^2;
Qraw = Qform /. {Fw -> kc*Gw, Fpi -> ka*Gpi};
Qquad = kc^2*Qww*Gw^2 + 2*kc*ka*Qwpi*Gw*Gpi + ka^2*Qpipi*Gpi^2;
AssertZero["step05_quadratic_multiplier_Q_blocks", Simplify[Qraw - Qquad]];
