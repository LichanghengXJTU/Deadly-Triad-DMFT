cw = etaw/(Bbatch*Sqrt[Ndim]);
cpi = etapi/(Bbatch*Sqrt[Mdim]);
SfourierLHS = Xhatw*(wnext - wcur - cw*rho*Deltav*phis) + Xhatpi*(thetapinext - thetapicur - cpi*fstar*rho*Deltav*Ract*psis/(sigpi^2)) + Xhatmu*(thetamunext - thetamucur - etamu*(thetapicur - thetamucur)) + XhatDelta*(Deltav - rstep - (gamma*wcur*phisp - wcur*phis)/Sqrt[Ndim]) + Xhattau*(tau - mubase - thetamucur*psis/Sqrt[Mdim] + thetapicur*psis/Sqrt[Mdim]) + Jnw*wcur + Jnpi*thetapicur + Jnmu*thetamucur;
Jphi = XhatDelta*wcur/Sqrt[Ndim] - cw*Xhatw*rho*Deltav;
Jphip = -gamma*XhatDelta*wcur/Sqrt[Ndim];
Jpsi = Xhattau*(thetapicur - thetamucur)/Sqrt[Mdim] - cpi*fstar*rho*Deltav*Ract*Xhatpi/(sigpi^2);
Skin = Xhatw*(wnext - wcur) + Xhatpi*(thetapinext - thetapicur) + Xhatmu*(thetamunext - thetamucur - etamu*(thetapicur - thetamucur)) + XhatDelta*(Deltav - rstep) + Xhattau*(tau - mubase) + Jnw*wcur + Jnpi*thetapicur + Jnmu*thetamucur;
AssertZero["step03_fourier_current_split", Expand[SfourierLHS - (Skin + Jphi*phis + Jphip*phisp + Jpsi*psis)]];
