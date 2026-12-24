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

(* V0238 / D / M, critic learned, actor trace. Indices n and b start at zero. *)
(* Take the coefficient of the common Fourier factor. External sources including the terminal term are separate. *)
(* The learned update uses the successor feature. Its independent local field constraints are collected below. *)
Theorem v0238_ngq_step03_fourier_trace_split :
  forall (L N M B : nat)
    (gamma sigPi etaW etaPi etaMu lam etaF : R)
    (X Xhat : nat -> Param4)
    (phi psi : nat -> nat -> Vec)
    (cur nxt : nat -> nat -> nat)
    (bPi bMu bPiHat bMuHat : Vec)
    (sampleReward deltaVal tauVal rho rAct delHat tauHat : Mat)
    (interest : Mat)
    (traceIn Fhat : Mat)
    (fCur fNxt fCurHat fNxtHat : Mat),
    let cw := etaW / ((INR B) * sqrt (INR N)) in
    let cpi := etaPi / ((INR B) * sqrt (INR M)) in
    let ceta := etaF / ((INR B) * sqrt (INR M)) in
    let invM := 1 / sqrt (INR M) in
    let traceF := fun (n b : nat) => match b with O => (match n with O => interest n (cur n O) | S m => traceIn m B end) | S _ => traceIn n b end in
    let aux := fun (n : nat) => (
      mkAuxB (deltaVal n)
      (tauVal n)
      (delHat n)
      (tauHat n)
      (fun b => fCur n b * rho n b * deltaVal n b)
      (fun b => traceF n b * rho n b * deltaVal n b * rAct n b / (sigPi ^ 2))
      (fun _ => 0)) in
    let etaForce := fun (n b : nat) => interest n (nxt n b) + gamma * rho n b * fCur n b - fNxt n b in
    let zeroHat := fun (_ _ : nat) => (0 : R) in
    (sumN L (fun n => S_fourier_4sec_step_LHS N M M B gamma 0 1 cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (X (S n)) (Xhat n) (zero_sources4 n) (aux n)
       (etaForce n) (fNxt n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN M (fun j =>
        -((p4_pi (Xhat n)) j * (etaPi * lam * ((p4_mu (X n)) j - (p4_pi (X n)) j)))
        - (p4_mu (Xhat n)) j * (etaMu * ((p4_pi (X n)) j - (p4_mu (X n)) j))))
    + sumN L (fun n => bPiHat n * (bPi (S n) - bPi n - etaPi * lam * (bMu n - bPi n))
       + bMuHat n * (bMu (S n) - bMu n - etaMu * (bPi n - bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        -(delHat n b * sampleReward n b) - tauHat n b * (bMu n - bPi n)))
    + sumN L (fun n => sumN B (fun b =>
        fCurHat n b * (fCur n b - 1 - invM * dot M (p4_aux (X n)) (psi n (cur n b)))))
    + sumN L (fun n => sumN B (fun b =>
        fNxtHat n b * (fNxt n b - 1 - invM * dot M (p4_aux (X n)) (psi n (nxt n b)))))
    + sumN L (fun n => sumN B (fun b =>
        Fhat n b * (traceF n (S b) - interest n (nxt n b) - gamma * rho n b * traceF n b)))) =
    (sumN L (fun n => S_kin_4sec_step N M M B 0 1 (X n) (X (S n)) (Xhat n) (zero_sources4 n) (aux n) (fNxt n) (zeroHat n))
    + sumN L (fun n => sumN M (fun j =>
        etaPi * lam * (p4_pi (Xhat n)) j * ((p4_pi (X n)) j - (p4_mu (X n)) j)
        + etaMu * (p4_mu (Xhat n)) j * ((p4_mu (X n)) j - (p4_pi (X n)) j)))
    + sumN L (fun n => bPiHat n * (bPi (S n) - ((1-etaPi*lam)*bPi n + etaPi*lam*bMu n))
       + bMuHat n * (bMu (S n) - (etaMu*bPi n + (1-etaMu)*bMu n)))
    + sumN L (fun n => sumN B (fun b =>
        tauHat n b * bPi n - tauHat n b * bMu n - sampleReward n b * delHat n b))
    + sumN L (fun n => sumN B (fun b =>
        fCurHat n b * (fCur n b - 1)))
    + sumN L (fun n => sumN B (fun b =>
        fNxtHat n b * (fNxt n b - 1)))
    + sumN L (fun n => sumN B (fun b =>
        Fhat n b * traceF n (S b) - Fhat n b * (interest n (nxt n b) + gamma * rho n b * traceF n b)))) +
    (sumN L (fun n => S_feature_4sec_step N M M B gamma cw cpi 0 ceta
       (phi n) (psi n) (psi n) (fun _ => 0) (X n) (Xhat n) (aux n)
       (etaForce n) (zeroHat n) (cur n) (nxt n) (nxt n))
    + sumN L (fun n => sumN B (fun b =>
        -(invM * fCurHat n b * dot M (p4_aux (X n)) (psi n (cur n b)))))
    + sumN L (fun n => sumN B (fun b =>
        -(invM * fNxtHat n b * dot M (p4_aux (X n)) (psi n (nxt n b)))))).
Proof.
  intros. cbv zeta.
  apply Step03_addKin.
  apply Step03_join.
  apply Step03_join.
  apply Step03_addKin.
  apply Step03_addKin.
  apply Step03_addKin.
  - apply eq41_multi_iteration_fourier_4sec_split.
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
  - apply Step03_splitSum. intros n hn.
    apply Step03_splitSum. intros b hi.
    ring.
  - apply sumN_ext. intros n hn.
    apply sumN_ext. intros b hi.
    ring.
Qed.
