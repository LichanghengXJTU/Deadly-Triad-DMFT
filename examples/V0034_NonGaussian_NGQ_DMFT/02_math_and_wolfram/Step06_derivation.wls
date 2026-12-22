DeclarePositive["kww", "kpp", "kmm"];
SpairMult = -(lamw^2/kww + lamp^2/kpp + lamm^2/kmm);
StrajMult = 2*(lamw*Cw + lamp*Cp + lamm*Cm);
Spair = SpairMult /. {lamw -> kww*Cw, lamp -> kpp*Cp, lamm -> kmm*Cm};
Straj = StrajMult /. {lamw -> kww*Cw, lamp -> kpp*Cp, lamm -> kmm*Cm};
SAC = 2*kpm*Cp*Cm;
SGA = kww*Cw^2 + kpp*Cp^2 + kmm*Cm^2 + 2*kpm*Cp*Cm;
AssertZero["ngq_step06_weighted_three_part_split", Expand[Spair + SAC + Straj - SGA]];
