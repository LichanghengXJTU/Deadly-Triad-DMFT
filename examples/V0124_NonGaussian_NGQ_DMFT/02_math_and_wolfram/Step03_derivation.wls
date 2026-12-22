DeclarePositive["etaW", "etaPi", "Bbatch", "invsqrtN", "invsqrtM", "gval", "rhom", "sigpi", "Fcur", "Fnxt", "Delcur", "Ract", "inext", "xval", "phicur", "phinext", "psicur", "hw", "hpi", "hmu", "hF", "hDel", "hTau", "wcur", "wnxt", "thpcur", "thpnxt", "thmcur", "thmnxt", "rval", "bmu", "taucur"];
kzero = 1 + xval/2;
StotLHS = hw*(wnxt - wcur) + hpi*(thpnxt - thpcur) + hmu*(thmnxt - thmcur) + hF*(Fnxt - inext - gval*rhom*Fcur) + hDel*(Delcur - rval - gval*wcur*phinext*invsqrtN + wcur*phicur*invsqrtN) + hTau*(taucur - bmu - thmcur*psicur*invsqrtM + thpcur*psicur*invsqrtM) - etaW*invsqrtN/Bbatch*Fcur*rhom*Delcur*hw*phicur - etaPi*invsqrtM/Bbatch*kzero*rhom*Delcur*Ract/sigpi^2*hpi*psicur;
SkinNGQ = hw*(wnxt - wcur) + hpi*(thpnxt - thpcur) + hmu*(thmnxt - thmcur) + hF*(Fnxt - inext - gval*rhom*Fcur) + hDel*(Delcur - rval) + hTau*(taucur - bmu);
Jphi = -etaW*invsqrtN/Bbatch*Fcur*rhom*Delcur*hw + hDel*wcur*invsqrtN;
Jphip = -gval*hDel*wcur*invsqrtN;
Jpsi = -etaPi*invsqrtM/Bbatch*kzero*rhom*Delcur*Ract/sigpi^2*hpi + hTau*(thpcur - thmcur)*invsqrtM;
SfeatNGQ = Jphi*phicur + Jphip*phinext + Jpsi*psicur;
AssertZero["ngq_step03_fourier_trace_split", Simplify[StotLHS - (SkinNGQ + SfeatNGQ)]];
