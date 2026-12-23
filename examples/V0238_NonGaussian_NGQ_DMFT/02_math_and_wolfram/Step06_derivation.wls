Lw = Bbatch*kw*Hw;
Lpi = Bbatch*kpi*Hpi;
Lmu = Bbatch*kmu*Hmu;
Leta = Bbatch*keta*Heta;
Spair = Lw*Hw + Lpi*Hpi + Lmu*Hmu + Leta*Heta;
SAC = -Lw^2/(2*Bbatch*kw) - Lpi^2/(2*Bbatch*kpi) - Lmu^2/(2*Bbatch*kmu) - Leta^2/(2*Bbatch*keta) - (kw*Qw + kpi*Qpi + kmu*Qmu + keta*Qeta)/2;
Straj = (kw*Qw + kpi*Qpi + kmu*Qmu + keta*Qeta)/2;
SGA = Bbatch*(kw*Hw^2 + kpi*Hpi^2 + kmu*Hmu^2 + keta*Heta^2)/2;
AssertZero["ngq_step06_weighted_three_part_split", Simplify[Spair + SAC + Straj - SGA]];
