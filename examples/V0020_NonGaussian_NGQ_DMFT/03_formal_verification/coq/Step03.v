From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Theorem v0020_ngq_step03_fourier_trace_split :
  forall (Fhat Fnext inext gamma rho Ftr Dhat Delta r That tau mmu mpi
          B What wnext w ThetahatPi thetapiNext thetapi
          ThetahatMu thetamuNext thetamu Jw Jpi Jmu logPsig logPmu
          etaW etaPi Ract sigpi phi phiprime psi sqrtN sqrtM : R),
    B <> 0 ->
    sigpi <> 0 ->
    sqrtN <> 0 ->
    sqrtM <> 0 ->
    Fhat * (Fnext - inext - gamma * rho * Ftr)
    + Dhat * (Delta - r - gamma * w * phiprime / sqrtN + w * phi / sqrtN)
    + That * (tau - mmu + mpi)
    + ((1 / B) * What * (wnext - w)
       - What * etaW * rho * Delta * phi / (B * sqrtN))
    + ((1 / B) * ThetahatPi * (thetapiNext - thetapi)
       - ThetahatPi * etaPi * Ftr * rho * Delta * Ract * psi / (B * sqrtM * sigpi ^ 2))
    + (1 / B) * ThetahatMu * (thetamuNext - thetamu)
    + (Jw * w + Jpi * thetapi + Jmu * thetamu)
    + (- logPsig - logPmu)
    =
    (Fhat * (Fnext - inext - gamma * rho * Ftr)
     + Dhat * (Delta - r)
     + That * (tau - mmu + mpi)
     + (1 / B) * What * (wnext - w)
     + (1 / B) * ThetahatPi * (thetapiNext - thetapi)
     + (1 / B) * ThetahatMu * (thetamuNext - thetamu)
     + (Jw * w + Jpi * thetapi + Jmu * thetamu)
     + (- logPsig - logPmu))
    +
    ((Dhat * w - etaW * rho * Delta * What / B) * phi / sqrtN
     + (- gamma * Dhat * w) * phiprime / sqrtN
     + (- etaPi * Ftr * rho * Delta * Ract * ThetahatPi / (B * sigpi ^ 2)) * psi / sqrtM).
Proof.
  intros Fhat Fnext inext gamma rho Ftr Dhat Delta r That tau mmu mpi
         B What wnext w ThetahatPi thetapiNext thetapi
         ThetahatMu thetamuNext thetamu Jw Jpi Jmu logPsig logPmu
         etaW etaPi Ract sigpi phi phiprime psi sqrtN sqrtM
         HB Hsig HN HM.
  field; repeat split; try assumption; nra.
Qed.
