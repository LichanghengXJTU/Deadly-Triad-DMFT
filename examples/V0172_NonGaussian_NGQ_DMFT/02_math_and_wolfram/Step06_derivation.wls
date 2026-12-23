qy = qww + qpp + qee + 2*qwp + 2*qwe + 2*qpe;
sy = sw + sp + se;
Spair = (sy^2 + sm^2)/Bbatch;
SAC = lamw*sw + lamp*sp + lame*se + lammu*sm;
Straj = qy - sy^2/Bbatch + qm - sm^2/Bbatch - lamw*sw - lamp*sp - lame*se - lammu*sm;
SGA = qy + qm;
AssertZero["ngq_step06_weighted_three_part_split", Expand[Spair + SAC + Straj - SGA]];
