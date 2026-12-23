From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma step03_dot_scale_l :
  forall (N : nat) (c : R) (u v : Vec),
    dot N (fun j => c * u j) v = c * dot N u v.
Proof.
  intros N c u v.
  unfold dot.
  assert (Hsum :
    sumN N (fun j => (c * u j) * v j) =
    sumN N (fun j => c * (u j * v j))).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hsum, sumN_scale_l.
  reflexivity.
Qed.

Lemma step03_dot_sub_l :
  forall (N : nat) (u v w : Vec),
    dot N (fun j => u j - v j) w = dot N u w - dot N v w.
Proof.
  intros N u v w.
  unfold dot.
  assert (Hsum :
    sumN N (fun j => (u j - v j) * w j) =
    sumN N (fun j => u j * w j - v j * w j)).
  { apply sumN_ext. intros j Hj. ring. }
  rewrite Hsum, sumN_minus.
  reflexivity.
Qed.

Definition step03_theta_diff (u v : Vec) : Vec :=
  fun j => u j - v j.

Definition step03_Jphi (invN DeltaHat cw : R) (w wHat : Vec) : Vec :=
  fun j => invN * (DeltaHat * w j - cw * wHat j).

Definition step03_Jphip (invN gamma DeltaHat : R) (w : Vec) : Vec :=
  fun j => invN * ((-(gamma * DeltaHat)) * w j).

Definition step03_Jpsi
    (invM tauHat cth : R)
    (thetaPi thetaMu thetaHatPi : Vec) : Vec :=
  fun j => invM * (tauHat * (thetaPi j - thetaMu j) - cth * thetaHatPi j).

Definition step03_LHS
    (N : nat) (X Xnext XC Xhat : Param3)
    (Phi Phip Psi : Vec)
    (invN invM cw cth DeltaHat tauHat Fhat sHat bHat
     Delta r bmu bpi tau Fnext inext gamma rho F snext spnext bnext cb : R) : R :=
  dot N (p_w Xhat) (fun j => p_w Xnext j - p_w X j)
  - cw * invN * dot N (p_w Xhat) Phi
  + dot N (p_pi Xhat) (fun j => p_pi Xnext j - p_pi XC j)
  - cth * invM * dot N (p_pi Xhat) Psi
  + dot N (p_mu Xhat) (fun j => p_mu Xnext j - p_mu XC j)
  + DeltaHat * (Delta - r + invN * (dot N (p_w X) Phi - gamma * dot N (p_w X) Phip))
  + tauHat * (tau - bmu + bpi + invM * dot N (step03_theta_diff (p_pi X) (p_mu X)) Psi)
  + Fhat * (Fnext - inext - gamma * rho * F)
  + sHat * (snext - spnext)
  + bHat * (bnext - cb).

Definition step03_Skin
    (N : nat) (X Xnext XC Xhat : Param3)
    (DeltaHat tauHat Fhat sHat bHat
     Delta r bmu bpi tau Fnext inext gamma rho F snext spnext bnext cb : R) : R :=
  dot N (p_w Xhat) (fun j => p_w Xnext j - p_w X j)
  + dot N (p_pi Xhat) (fun j => p_pi Xnext j - p_pi XC j)
  + dot N (p_mu Xhat) (fun j => p_mu Xnext j - p_mu XC j)
  + bHat * (bnext - cb)
  + DeltaHat * (Delta - r)
  + tauHat * (tau - bmu + bpi)
  + Fhat * (Fnext - inext - gamma * rho * F)
  + sHat * (snext - spnext).

Definition step03_Sfeat
    (N : nat) (X Xhat : Param3) (Phi Phip Psi : Vec)
    (invN invM cw cth DeltaHat tauHat gamma : R) : R :=
  dot N (step03_Jphi invN DeltaHat cw (p_w X) (p_w Xhat)) Phi
  + dot N (step03_Jphip invN gamma DeltaHat (p_w X)) Phip
  + dot N (step03_Jpsi invM tauHat cth (p_pi X) (p_mu X) (p_pi Xhat)) Psi.

Theorem v0248_ngq_step03_fourier_trace_split :
  forall (N : nat) (X Xnext XC Xhat : Param3)
         (Phi Phip Psi : Vec)
         (invN invM cw cth DeltaHat tauHat Fhat sHat bHat
          Delta r bmu bpi tau Fnext inext gamma rho F snext spnext bnext cb : R),
    step03_LHS N X Xnext XC Xhat Phi Phip Psi
      invN invM cw cth DeltaHat tauHat Fhat sHat bHat
      Delta r bmu bpi tau Fnext inext gamma rho F snext spnext bnext cb =
    step03_Skin N X Xnext XC Xhat
      DeltaHat tauHat Fhat sHat bHat
      Delta r bmu bpi tau Fnext inext gamma rho F snext spnext bnext cb
    + step03_Sfeat N X Xhat Phi Phip Psi
        invN invM cw cth DeltaHat tauHat gamma.
Proof.
  intros N X Xnext XC Xhat Phi Phip Psi
         invN invM cw cth DeltaHat tauHat Fhat sHat bHat
         Delta r bmu bpi tau Fnext inext gamma rho F snext spnext bnext cb.
  unfold step03_LHS, step03_Skin, step03_Sfeat.
  unfold step03_Jphi, step03_Jphip, step03_Jpsi.
  assert (HJphi :
    dot N (fun j => invN * (DeltaHat * p_w X j - cw * p_w Xhat j)) Phi =
    invN * (DeltaHat * dot N (p_w X) Phi - cw * dot N (p_w Xhat) Phi)).
  { rewrite step03_dot_scale_l.
    rewrite step03_dot_sub_l.
    rewrite step03_dot_scale_l.
    rewrite step03_dot_scale_l.
    reflexivity. }
  assert (HJphip :
    dot N (fun j => invN * ((-(gamma * DeltaHat)) * p_w X j)) Phip =
    invN * ((-(gamma * DeltaHat)) * dot N (p_w X) Phip)).
  { rewrite step03_dot_scale_l.
    rewrite step03_dot_scale_l.
    reflexivity. }
  assert (HJpsi :
    dot N
      (fun j => invM * (tauHat * (p_pi X j - p_mu X j) - cth * p_pi Xhat j))
      Psi =
    invM * (tauHat * dot N (step03_theta_diff (p_pi X) (p_mu X)) Psi
            - cth * dot N (p_pi Xhat) Psi)).
  { rewrite step03_dot_scale_l.
    rewrite step03_dot_sub_l.
    rewrite step03_dot_scale_l.
    rewrite step03_dot_scale_l.
    unfold step03_theta_diff.
    reflexivity. }
  rewrite HJphi, HJphip, HJpsi.
  ring.
Qed.
