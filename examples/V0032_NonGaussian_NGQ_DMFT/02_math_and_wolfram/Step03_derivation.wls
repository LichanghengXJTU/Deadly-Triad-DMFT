Jphi = DeltaHat*w/denN - etaw/(Bbatch*denN)*What*Ftr*rho*Delta;
JphiP = -gamma*DeltaHat*w/denN;
Jpsi = tauHat*(thetapi - thetamu)/denM - etapi/(Bbatch*denM)*ThetapiHat*rho*Delta*Ract/sigpi^2;
SkinNGQ = What*(wNext - w) + ThetapiHat*(thetaPinext - thetapi) + ThetamuHat*(thetaMuNext - thetamu) + Fhat*(Fnext - inext - gamma*rho*Ftr) + DeltaHat*(Delta - r) + tauHat*(tau - bmu + bpi);
SfeatNGQ = Jphi*phiFeat + JphiP*phiPFeat + Jpsi*psiFeat;
StotLHS = What*(wNext - w) - etaw/(Bbatch*denN)*What*Ftr*rho*Delta*phiFeat + ThetapiHat*(thetaPinext - thetapi) - etapi/(Bbatch*denM)*ThetapiHat*rho*Delta*Ract/sigpi^2*psiFeat + ThetamuHat*(thetaMuNext - thetamu) + Fhat*(Fnext - inext - gamma*rho*Ftr) + DeltaHat*(Delta - r) + DeltaHat*w*phiFeat/denN - gamma*DeltaHat*w*phiPFeat/denN + tauHat*(tau - bmu + bpi) + tauHat*(thetapi - thetamu)*psiFeat/denM;
AssertZero["ngq_step03_fourier_trace_split", Expand[StotLHS - (SkinNGQ + SfeatNGQ)]];
