SfourierLHS = hatw*(wnext - wn) + hatpi*(pinext - pin) + hatmu*(munext - mun) + hateta*(etanext - etan) + Deltahat*(Deltafld - rval - gamma*invN*wn*phisp + invN*wn*phis) + tauhat*(tauFld - bmuval - invM*mun*psis + invM*pin*psis) + Rhat*(Rfld - aval + invM*pin*psis) + fshat*(fsloc - 1 - invM*etan*psis) + fsphat*(fsploc - 1 - invM*etan*psisp) - cw*hatw*fsloc*rho*Deltafld*phis - cpi*hatpi*rho*Deltafld*Rfld*psis/sigpisq - ceta*hateta*(iimp + gamma*rho*fsloc - fsploc)*psisp;
Jphi = -cw*fsloc*rho*Deltafld*hatw + Deltahat*invN*wn;
Jphip = -Deltahat*gamma*invN*wn;
Jpsi = -cpi*rho*Deltafld*Rfld*hatpi/sigpisq + tauhat*invM*(pin - mun) + Rhat*invM*pin - fshat*invM*etan;
Jpsip = -ceta*(iimp + gamma*rho*fsloc - fsploc)*hateta - fsphat*invM*etan;
Skin = hatw*(wnext - wn) + hatpi*(pinext - pin) + hatmu*(munext - mun) + hateta*(etanext - etan) + Deltahat*(Deltafld - rval) + tauhat*(tauFld - bmuval) + Rhat*(Rfld - aval) + fshat*(fsloc - 1) + fsphat*(fsploc - 1);
SsplitRHS = Skin + Jphi*phis + Jphip*phisp + Jpsi*psis + Jpsip*psisp;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - SsplitRHS]];
