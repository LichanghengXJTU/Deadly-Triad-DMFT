From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

(* Sampling T, critic learned, actor trace. Fobs is the old batch endpoint. One weight vector for both observations. *)
Theorem v0263_ngq_step10_frechet_covariance_evolution :
    (forall (Q S_cnt : nat) (wq : Vec) (ind_state : nat -> nat -> R) (z_next : nat -> Vec) (i k : nat),
    sumN Q wq = 1 ->
  (forall q, (q < Q)%nat -> sumN S_cnt (fun s => ind_state q s) = 1) ->
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s)) = 1 /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * z_next q i)) =
    sumN Q (fun q => wq q * z_next q i) /\
  sumN S_cnt (fun s => sumN Q (fun q => wq q * ind_state q s * (z_next q i * z_next q k))) =
    sumN Q (fun q => wq q * (z_next q i * z_next q k))) /\
    (forall (Q : nat) (wq : Vec) (z zNew : nat -> Vec) (i k : nat),
       let dz := fun q r => zNew q r - z q r in
       let z_bar := fun r => sumN Q (fun q => wq q * z q r) in
       let dz_bar := fun r => sumN Q (fun q => wq q * dz q r) in
       let Sig_zz := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (z q s - z_bar s)) in
       let C_ng := fun r s => sumN Q (fun q => wq q * (z q r - z_bar r) * (dz q s - dz_bar s)) in
       let Sig_dd := fun r s => sumN Q (fun q => wq q * (dz q r - dz_bar r) * (dz q s - dz_bar s)) in
       let M_next := fun r s => Sig_zz r s + C_ng r s + C_ng s r + Sig_dd r s in
       (sumN Q (fun q => wq q * zNew q i) = z_bar i + dz_bar i) /\
       (sumN Q (fun q => wq q * (zNew q i - (z_bar i + dz_bar i)) *
                                 (zNew q k - (z_bar k + dz_bar k))) = M_next i k) /\
       (M_next k i = M_next i k)) /\
    (forall (B : nat) (Fobs interestStart gamma : R) (F interestNext rho : Vec),
       F 0%nat = interestStart ->
       (forall b, (b < B)%nat -> F (b+1)%nat = interestNext b + gamma * rho b * F b) ->
       F B - Fobs = (interestStart - Fobs) + sumN B (fun b => interestNext b + gamma * rho b * F b - F b)) /\
    (forall (pi mu etaPi etaMu lam Gpi : R),
       ((1 - etaPi * lam) * pi + etaPi * lam * mu + Gpi - pi = etaPi * lam * (mu - pi) + Gpi) /\
       (etaMu * pi + (1 - etaMu) * mu - mu = etaMu * (pi - mu))) /\
    (forall (invB etaW etaPi criticMultiplier Fcurrent rho rew gamma vNext v score : R),
       (invB * etaW * criticMultiplier * rho * (rew + gamma * vNext - v)) *
       (invB * etaPi * Fcurrent * rho * (rew + gamma * vNext - v) * score) =
       invB ^ 2 * etaW * etaPi * criticMultiplier * Fcurrent * rho ^ 2 * (rew + gamma * vNext - v) ^ 2 * score) /\
    (forall (invB etaF iNext gamma rho f fNext : R),
       invB * etaF * (iNext + gamma * rho * f - fNext) =
       invB * etaF * iNext + invB * etaF * gamma * rho * f - invB * etaF * fNext) /\
    (forall (Q : nat) (w x y : Vec),
       let xbar := sumN Q (fun q => w q * x q) in
       let ybar := sumN Q (fun q => w q * y q) in
       sumN Q w = 1 ->
       sumN Q (fun q => w q * (x q - xbar) * (y q - ybar)) =
       sumN Q (fun q => w q * (x q * y q)) - xbar * ybar).
Proof.
  split. {
    exact eq46_functional_particle_pushforward_conservation.
  }
  split. {
    intros Q wq z zNew i k dz z_bar dz_bar Sig_zz C_ng Sig_dd M_next.
    destruct (eq47_ngq_frechet_mean_and_symmetric_covariance_evolution Q wq z dz i k) as [Hm [Hc Hs]].
    split.
    - transitivity (sumN Q (fun q => wq q * (z q i + dz q i))); [|exact Hm]. apply sumN_ext. intros q _. unfold dz. ring.
    - split. { transitivity (sumN Q (fun q => wq q * ((z q i + dz q i) - (z_bar i + dz_bar i)) * ((z q k + dz q k) - (z_bar k + dz_bar k)))); [|exact Hc].
               apply sumN_ext. intros q _. unfold dz, z_bar, dz_bar. ring. }
      exact Hs.
  }
  split. {
    intros B Fobs interestStart gamma F interestNext rho hs hf.
    assert (tel : forall t, F t - F 0%nat = sumN t (fun b => F (b+1)%nat - F b)).
    { intros t. induction t as [|n ih].
       - cbn [sumN]. ring.
       - cbn [sumN]. rewrite <- ih, Nat.add_1_r. ring. }
    assert (hsum : sumN B (fun b => interestNext b + gamma * rho b * F b - F b) =
                   sumN B (fun b => F (b+1)%nat - F b)).
    { apply sumN_ext. intros b hb. rewrite (hf b hb). reflexivity. }
    rewrite hsum, <- tel, hs. ring.
  }
  split. {
    intros; split; ring.
  }
  split. {
    intros; ring.
  }
  split. {
    intros; ring.
  }
  intros Q w x y xbar ybar hs.
  transitivity (sumN Q (fun q => w q * (x q * y q)) - sumN Q (fun q => ybar * (w q * x q)) - sumN Q (fun q => xbar * (w q * y q)) + sumN Q (fun q => (xbar * ybar) * w q)).
  - rewrite <- sumN_minus, <- sumN_minus, <- sumN_plus. apply sumN_ext. intros. ring.
  - rewrite sumN_scale_l, sumN_scale_l, sumN_scale_l, hs. unfold xbar,ybar. ring.
Qed.
