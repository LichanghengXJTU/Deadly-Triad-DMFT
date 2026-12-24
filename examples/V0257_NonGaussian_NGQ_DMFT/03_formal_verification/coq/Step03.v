From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier
  Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST
  Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Lemma Step03_join : forall (l k f x y z:R),
  l=k+f -> x=y+z -> l+x=(k+y)+(f+z).
Proof. intros l k f x y z a b. rewrite a,b. ring. Qed.

Lemma Step03_addKin : forall (l k f x y:R),
  l=k+f -> x=y -> l+x=(k+y)+f.
Proof. intros l k f x y a b. rewrite a,b. ring. Qed.

Lemma Step03_splitSum : forall (d:nat) (x y z:Vec),
  (forall i, (i < d)%nat -> x i = y i + z i) -> sumN d x = sumN d y + sumN d z.
Proof. intros d x y z h. rewrite <- sumN_plus. apply sumN_ext. exact h. Qed.

(* V0257 / D / T, critic trace, actor exact. Indices n and b start at zero. *)
(* Take the coefficient of the common Fourier factor. External sources including the terminal term are separate. *)
Theorem v0257_ngq_step03_fourier_trace_split :
  forall (L N M B : nat)
    (gamma sigPi etaW etaPi etaMu lam : R)
    (X Xhat : nat -> Param3)
    (phi psi : nat -> nat -> Vec)
    (cur nxt : nat -> nat -> nat)
    (bPi bMu bPiHat bMuHat : Vec)
    (sampleReward deltaVal tauVal rho rAct delHat tauHat : Mat)
    (dPiGamma qMu : Mat)
    (interest : Mat)
    (traceF Fhat : Mat)
    (initHat : Vec)
    (beta2 betaHat : Mat)
    (betaInitHat : Vec)
    (action rHat : Mat),
    let cw := etaW / ((INR B) * sqrt (INR N)) in
    let cpi := etaPi / ((INR B) * sqrt (INR M)) in
    let invM := 1 / sqrt (INR M) in
    let aux := fun (n : nat) => (
      mkAuxB (deltaVal n)
      (tauVal n)
      (delHat n)
      (tauHat n)
      (fun b => traceF n b * rho n b * deltaVal n b)
      (fun b => (dPiGamma n (cur n b) / qMu n (cur n b)) * rho n b * deltaVal n b * rAct n b / (sigPi ^ 2))
      (fun _ => 0)) in
    (sumN L (fun n => S_fourier_step_LHS N M B gamma 0 cw cpi 0
       (phi n) (psi n) (fun _ => 0) (X n) (X (S n)) (Xhat n) (zero_sources n) (aux n) (cur n) (nxt n))
    + sumN L (fun n => sumN M (fun j =>
        -((p_pi (Xhat n)) j * (etaPi * lam * ((p_mu (X n)) j - (p_pi (X n)) j)))
        - (p_mu (Xhat n)) j * (etaMu * ((p_pi (X n)) j - (p_mu (X n)) j))))
    + sumN L (fun n => bPiHat n * (bPi (S n) - bPi n - etaPi * lam * (bMu n - bPi n))
       + bMuHat n * (bMu (S n) - bMu n - etaMu * (bPi n - bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        -(delHat n b * sampleReward n b) - tauHat n b * (bMu n - bPi n)))
    + sumN L (fun n => sumN B (fun b =>
        rHat n b * (rAct n b - action n b + bPi n + invM * dot M (p_pi (X n)) (psi n (cur n b)))))
    + sumN L (fun n => initHat n * (traceF n O - interest n (cur n O)))
    + sumN L (fun n => sumN (Nat.pred B) (fun b =>
        Fhat n b * (traceF n (S b) - interest n (nxt n b) - gamma * rho n b * traceF n b)))
    + sumN L (fun n => betaInitHat n * (beta2 n O - interest n (cur n O)^2))
    + sumN L (fun n => sumN (Nat.pred B) (fun b =>
        betaHat n b * (beta2 n (S b) - (interest n (nxt n b) + gamma * rho n b * traceF n b)^2 - (gamma*rho n b)^2 * (beta2 n b - traceF n b^2))))) =
    (sumN L (fun n => S_kin_src_aux_step N M B 0 (X n) (X (S n)) (Xhat n) (zero_sources n) (aux n))
    + sumN L (fun n => sumN M (fun j =>
        etaPi * lam * (p_pi (Xhat n)) j * ((p_pi (X n)) j - (p_mu (X n)) j)
        + etaMu * (p_mu (Xhat n)) j * ((p_mu (X n)) j - (p_pi (X n)) j)))
    + sumN L (fun n => bPiHat n * (bPi (S n) - ((1-etaPi*lam)*bPi n + etaPi*lam*bMu n))
       + bMuHat n * (bMu (S n) - (etaMu*bPi n + (1-etaMu)*bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        tauHat n b * bPi n - tauHat n b * bMu n - sampleReward n b * delHat n b))
    + sumN L (fun n => sumN B (fun b =>
        rHat n b * (rAct n b - action n b + bPi n)))
    + sumN L (fun n => initHat n * traceF n O - initHat n * interest n (cur n O))
    + sumN L (fun n => sumN (Nat.pred B) (fun b =>
        Fhat n b * traceF n (S b) - Fhat n b * (interest n (nxt n b) + gamma * rho n b * traceF n b)))
    + sumN L (fun n => betaInitHat n * beta2 n O - betaInitHat n * interest n (cur n O)^2)
    + sumN L (fun n => sumN (Nat.pred B) (fun b =>
        betaHat n b * (beta2 n (S b) - interest n (nxt n b)^2 - 2*gamma*rho n b*interest n (nxt n b)*traceF n b - gamma^2 * rho n b^2 * beta2 n b)))) +
    (sumN L (fun n => S_feature_linear_step N M B gamma cw cpi 0
       (phi n) (psi n) (fun _ => 0) (X n) (Xhat n) (aux n) (cur n) (nxt n))
    + sumN L (fun n => sumN B (fun b =>
        invM * rHat n b * dot M (p_pi (X n)) (psi n (cur n b))))).
Proof.
  intros. cbv zeta.
  apply Step03_addKin.
  apply Step03_addKin.
  apply Step03_addKin.
  apply Step03_addKin.
  apply Step03_join.
  apply Step03_addKin.
  apply Step03_addKin.
  apply Step03_addKin.
  - apply eq07b_multi_iteration_fourier_split.
  - apply sumN_ext. intros n hn.
    apply sumN_ext. intros j hi.
    ring.
  - apply sumN_ext. intros n hn.
    ring.
  - apply sumN_ext. intros n hn.
    apply sumN_ext. intros b hi.
    ring.
  - apply Step03_splitSum. intros n hn.
    apply Step03_splitSum. intros b hi.
    ring.
  - apply sumN_ext. intros n hn.
    ring.
  - apply sumN_ext. intros n hn.
    apply sumN_ext. intros b hi.
    ring.
  - apply sumN_ext. intros n hn.
    ring.
  - apply sumN_ext. intros n hn.
    apply sumN_ext. intros b hi.
    ring.
Qed.
