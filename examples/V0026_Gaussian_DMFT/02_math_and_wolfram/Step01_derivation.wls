DeclarePositive["sigpiSec01", "sigmuSec01"];
phaseJSec01 = JwSec01*wnSec01 + JpiSec01*thpinSec01 + JmuSec01*thmunSec01 + JetaSec01*etanSec01;
phaseJ0Sec01 = Expand[phaseJSec01 /. {JwSec01 -> 0, JpiSec01 -> 0, JmuSec01 -> 0, JetaSec01 -> 0}];
Z0Sec01 = Exp[phaseJ0Sec01];
AssertZero["step01_zero_source_norm", Simplify[Z0Sec01 - 1]];
RactSec01 = tauSec01 + sigmuSec01*xiSec01;
logRatioCompactSec01 = -RactSec01^2/(2*sigpiSec01^2) + xiSec01^2/2;
logRatioExpandedSec01 = -tauSec01^2/(2*sigpiSec01^2) - sigmuSec01*tauSec01*xiSec01/sigpiSec01^2 + (1 - sigmuSec01^2/sigpiSec01^2)*xiSec01^2/2;
AssertZero["step01_rho_exponent_split", Simplify[logRatioCompactSec01 - logRatioExpandedSec01]];
