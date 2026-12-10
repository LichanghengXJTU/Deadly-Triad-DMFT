From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0032DMFT Require Import V0032_Step01_06_Micro_Fourier_MacroAction.
Open Scope R_scope.

Definition v0032_Jphi_step03
  (DeltaHat w denN etaw Bbatch What Ftr rho Delta : R) : R :=
  DeltaHat * w / denN
  - (etaw / (Bbatch * denN)) * What * Ftr * rho * Delta.

Definition v0032_JphiP_step03
  (gamma DeltaHat w denN : R) : R :=
  - gamma * DeltaHat * w / denN.

Definition v0032_Jpsi_step03
  (tauHat thetapi thetamu denM etapi Bbatch ThetapiHat rho Delta Ract sigpi : R) : R :=
  tauHat * (thetapi - thetamu) / denM
  - (etapi / (Bbatch * denM)) * ThetapiHat * rho * Delta * Ract / sigpi ^ 2.

Definition v0032_Skin_step03
  (What wNext w ThetapiHat thetaPinext thetapi ThetamuHat thetaMuNext thetamu
   Fhat Fnext inext gamma rho Ftr DeltaHat Delta r tauHat tau bmu bpi : R) : R :=
  What * (wNext - w)
  + ThetapiHat * (thetaPinext - thetapi)
  + ThetamuHat * (thetaMuNext - thetamu)
  + Fhat * (Fnext - inext - gamma * rho * Ftr)
  + DeltaHat * (Delta - r)
  + tauHat * (tau - bmu + bpi).

Definition v0032_Sfeat_step03
  (Jphi JphiP Jpsi phiFeat phiPFeat psiFeat : R) : R :=
  Jphi * phiFeat + JphiP * phiPFeat + Jpsi * psiFeat.

Definition v0032_Stot_step03
  (What wNext w ThetapiHat thetaPinext thetapi ThetamuHat thetaMuNext thetamu
   Fhat Fnext inext gamma rho Ftr DeltaHat Delta r tauHat tau bmu bpi
   etaw Bbatch denN phiFeat etapi denM Ract sigpi psiFeat phiPFeat : R) : R :=
  What * (wNext - w)
  - (etaw / (Bbatch * denN)) * What * Ftr * rho * Delta * phiFeat
  + ThetapiHat * (thetaPinext - thetapi)
  - (etapi / (Bbatch * denM)) * ThetapiHat * rho * Delta * Ract / sigpi ^ 2 * psiFeat
  + ThetamuHat * (thetaMuNext - thetamu)
  + Fhat * (Fnext - inext - gamma * rho * Ftr)
  + DeltaHat * (Delta - r)
  + DeltaHat * w * phiFeat / denN
  - gamma * DeltaHat * w * phiPFeat / denN
  + tauHat * (tau - bmu + bpi)
  + tauHat * (thetapi - thetamu) * psiFeat / denM.

Theorem v0032_ngq_step03_fourier_trace_split :
  forall
    (What wNext w ThetapiHat thetaPinext thetapi ThetamuHat thetaMuNext thetamu
     Fhat Fnext inext gamma rho Ftr DeltaHat Delta r tauHat tau bmu bpi
     etaw Bbatch denN phiFeat etapi denM Ract sigpi psiFeat phiPFeat : R),
    Bbatch <> 0 ->
    denN <> 0 ->
    denM <> 0 ->
    sigpi <> 0 ->
    v0032_Stot_step03 What wNext w ThetapiHat thetaPinext thetapi ThetamuHat thetaMuNext thetamu
      Fhat Fnext inext gamma rho Ftr DeltaHat Delta r tauHat tau bmu bpi
      etaw Bbatch denN phiFeat etapi denM Ract sigpi psiFeat phiPFeat
    =
    v0032_Skin_step03 What wNext w ThetapiHat thetaPinext thetapi ThetamuHat thetaMuNext thetamu
      Fhat Fnext inext gamma rho Ftr DeltaHat Delta r tauHat tau bmu bpi
    +
    v0032_Sfeat_step03
      (v0032_Jphi_step03 DeltaHat w denN etaw Bbatch What Ftr rho Delta)
      (v0032_JphiP_step03 gamma DeltaHat w denN)
      (v0032_Jpsi_step03 tauHat thetapi thetamu denM etapi Bbatch ThetapiHat rho Delta Ract sigpi)
      phiFeat phiPFeat psiFeat.
Proof.
  intros What wNext w ThetapiHat thetaPinext thetapi ThetamuHat thetaMuNext thetamu
         Fhat Fnext inext gamma rho Ftr DeltaHat Delta r tauHat tau bmu bpi
         etaw Bbatch denN phiFeat etapi denM Ract sigpi psiFeat phiPFeat
         HB HN HM HS.
  assert (HBN : Bbatch * denN <> 0).
  { intro H; apply Rmult_integral in H; destruct H; contradiction. }
  assert (HBM : Bbatch * denM <> 0).
  { intro H; apply Rmult_integral in H; destruct H; contradiction. }
  assert (HS2 : sigpi ^ 2 <> 0).
  { intro H; apply HS; nra. }
  unfold v0032_Stot_step03, v0032_Skin_step03, v0032_Sfeat_step03,
         v0032_Jphi_step03, v0032_JphiP_step03, v0032_Jpsi_step03.
  field; try assumption; try exact HBN; try exact HBM; try exact HS2; nra.
Qed.
