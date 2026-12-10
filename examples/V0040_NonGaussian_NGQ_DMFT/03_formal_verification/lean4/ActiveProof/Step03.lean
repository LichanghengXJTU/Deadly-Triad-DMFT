import DMFTFoundations

noncomputable section

namespace V0040Cert

open DMFTFoundations

theorem v0040_ngq_step03_fourier_trace_split
    (Fhat Fnext inext gamma rho Ftr Dhat Dcur rval wcur phinext phicur
      Thhat taucur bp bm thpicur thmucur psicur
      what wnext etaw B feta etapi Ract sigpi
      thpihat thpinext thmuhat thmunext etahat etanext etacur etaf fetanex psinext
      sN sM : ℝ)
    (hN : sN ≠ 0) (hM : sM ≠ 0) (hB : B ≠ 0)
    (hBN : B * sN ≠ 0) (hBM : B * sM ≠ 0)
    (hsig : sigpi ≠ 0) (hsig2 : sigpi ^ 2 ≠ 0) :
    (Fhat * (Fnext - inext - gamma * rho * Ftr)
     + Dhat * (Dcur - rval - gamma * wcur * phinext / sN + wcur * phicur / sN)
     + Thhat * (taucur - (bp + thpicur * psicur / sM) + (bm + thmucur * psicur / sM))
     + what * (wnext - wcur - etaw / (B * sN) * feta * rho * Dcur * phicur)
     + thpihat * (thpinext - thpicur - etapi / (B * sM) * Ftr * rho * Dcur * Ract / sigpi ^ 2 * psicur)
     + thmuhat * (thmunext - thmucur)
     + etahat * (etanext - etacur - etaf / (B * sM) * (inext + gamma * rho * feta - fetanex) * psinext))
    =
    ((Fhat * (Fnext - inext - gamma * rho * Ftr)
      + Dhat * (Dcur - rval)
      + Thhat * (taucur - bp + bm)
      + what * (wnext - wcur)
      + thpihat * (thpinext - thpicur)
      + thmuhat * (thmunext - thmucur)
      + etahat * (etanext - etacur))
     + ((Dhat * wcur / sN - etaw / (B * sN) * feta * rho * Dcur * what) * phicur
        + (-gamma * Dhat * wcur / sN) * phinext
        + (-Thhat * (thpicur - thmucur) / sM
           - etapi / (B * sM) * Ftr * rho * Dcur * Ract / sigpi ^ 2 * thpihat) * psicur
        + (-etaf / (B * sM) * (inext + gamma * rho * feta - fetanex) * etahat) * psinext)) := by
  field_simp [hN, hM, hB, hBN, hBM, hsig, hsig2]
  ring

end V0040Cert
end
