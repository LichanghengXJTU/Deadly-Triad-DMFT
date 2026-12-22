Pair = -B*(lamw*lamp*qwp + lamw*lamm*qwm + lamw*lame*qwe + lamp*lamm*qpm + lamp*lame*qpe + lamm*lame*qme);
Ac = -(B/2)*(lamw^2*qww + lamp^2*qpp + lamm^2*qmm + lame^2*qee);
TrajSum = lamw*sw + lamp*spi + lamm*smu + lame*seta;
PairAcTraj = Pair + Ac + TrajSum;
SgaSum = lamw*sw + lamp*spi + lamm*smu + lame*seta - (B/2)*(lamw^2*qww + lamp^2*qpp + lamm^2*qmm + lame^2*qee + 2*(lamw*lamp*qwp + lamw*lamm*qwm + lamw*lame*qwe + lamp*lamm*qpm + lamp*lame*qpe + lamm*lame*qme));
AssertZero["ngq_step06_weighted_three_part_split", Simplify[PairAcTraj - SgaSum]];
