From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier Step04_06_GaussFeature_OP_MacroAction Step07_08_Saddle_Causality_HST Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

(* Local scalar charges for the configured multipliers at each visit.
   Tracking has zero sample force for either orientation of a cross block. The full physical product
   of any ordered coordinate pair is treated separately below. *)
Lemma step05_local_blocks :
  forall (B : nat) (sig2 gamma : R) (x feta fnext iNext rho delta Ract gOther : Vec),
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (1 + x b / 2) ^ 2 * (rho b * delta b) ^ 2)) /\
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (1 + x b / 2) * (feta b) * (rho b * delta b) * (rho b * delta b * Ract b / sig2))) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (feta b) * (1 + x b / 2) * (rho b * delta b * Ract b / sig2) * (rho b * delta b))) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (feta b) ^ 2 * (rho b * delta b * Ract b / sig2) ^ 2)) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) ^ 2) =
     sumN B (fun b => (iNext b - fnext b)^2 + 2 * (iNext b - fnext b) * gamma * rho b * feta b + gamma^2 * (rho b)^2 * (feta b)^2)) /\
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (1 + x b / 2) * (rho b * delta b) * (iNext b - fnext b) + (1 + x b / 2) * (rho b * delta b) * gamma * rho b * feta b)) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (feta b) * (rho b * delta b * Ract b / sig2) * (iNext b - fnext b) + (feta b) * (rho b * delta b * Ract b / sig2) * gamma * rho b * feta b)) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (iNext b - fnext b) * (1 + x b / 2) * (rho b * delta b) + gamma * rho b * feta b * (1 + x b / 2) * (rho b * delta b))) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (iNext b - fnext b) * (feta b) * (rho b * delta b * Ract b / sig2) + gamma * rho b * feta b * (feta b) * (rho b * delta b * Ract b / sig2))) /\
    (sumN B (fun b => 0 * gOther b) =
     sumN B (fun b => 0)) /\
    (sumN B (fun b => gOther b * 0) =
     sumN B (fun b => 0)).
Proof.
  intros. repeat split; apply sumN_ext; intros b _; ring.
Qed.

(* For one role, p and q enumerate every (visit, state-slot) on the path.
   K is the slot Gram. Columns i and a enumerate sector-time pairs.
   In the policy role X includes both target and behavior. *)
Definition step05_mix (D : nat) (a X : Mat) : Mat :=
  fun p j => sumN D (fun i => a p i * X i j).
Definition step05_add (A F : Mat) : Mat := fun p j => A p j + F p j.
Definition step05_bil (P W : nat) (K A F : Mat) : R :=
  sumN P (fun p => sumN P (fun q => K p q * dot W (A p) (F q))).
Definition step05_op (P W D E : nat) (K a b X Y : Mat) : R :=
  sumN D (fun i => sumN E (fun j => dot W (X i) (Y j) *
    sumN P (fun p => sumN P (fun q => a p i * K p q * b q j)))).

Lemma step05_mixDot (W D p : nat) (a X : Mat) (v : Vec) :
  dot W (step05_mix D a X p) v =
    sumN D (fun i => a p i * dot W (X i) v).
Proof.
  unfold dot, step05_mix. rewrite <- (sumN_ext W
    (fun k => sumN D (fun i => a p i * X i k * v k))
    (fun k => sumN D (fun i => a p i * X i k) * v k)
    (fun k _ => sumN_scale_r D (v k) (fun i => a p i * X i k))).
  rewrite sumN_comm. apply sumN_ext. intros i _.
  rewrite <- sumN_scale_l. apply sumN_ext. intros k _. ring.
Qed.

Lemma step05_exchange (P D : nat) (f : nat -> nat -> nat -> R) :
  sumN P (fun p => sumN P (fun q => sumN D (fun i => f p q i))) =
  sumN D (fun i => sumN P (fun p => sumN P (fun q => f p q i))).
Proof.
  rewrite (sumN_comm D P). apply sumN_ext. intros p _.
  apply sumN_comm.
Qed.

Lemma step05_group (P W D E : nat) (K a b X Y : Mat) :
  step05_bil P W K (step05_mix D a X) (step05_mix E b Y) = step05_op P W D E K a b X Y.
Proof.
  unfold step05_bil, step05_op.
  transitivity (sumN P (fun p => sumN P (fun q =>
    sumN D (fun i => sumN E (fun j =>
      dot W (X i) (Y j) * (a p i * K p q * b q j)))))).
  - apply sumN_ext. intros p _. apply sumN_ext. intros q _.
    rewrite step05_mixDot, <- sumN_scale_l.
    apply sumN_ext. intros i _. rewrite dot_comm, step05_mixDot.
    rewrite <- !sumN_scale_l. apply sumN_ext. intros j _.
    rewrite (dot_comm W (Y j)). ring.
  - rewrite (step05_exchange P D).
    apply sumN_ext. intros i _. rewrite (step05_exchange P E).
    apply sumN_ext. intros j _. rewrite <- sumN_scale_l.
    apply sumN_ext. intros p _. rewrite sumN_scale_l. reflexivity.
Qed.

Lemma step05_expand (P W : nat) (K A F : Mat)
    (sym : forall p q, K p q = K q p) :
  step05_bil P W K (step05_add A F) (step05_add A F) =
    step05_bil P W K A A + 2 * step05_bil P W K F A + step05_bil P W K F F.
Proof.
  assert (swap : step05_bil P W K A F = step05_bil P W K F A).
  { unfold step05_bil. rewrite sumN_comm. apply sumN_ext. intros p _.
    apply sumN_ext. intros q _. rewrite (sym q p), dot_comm. reflexivity. }
  replace (2 * step05_bil P W K F A) with (step05_bil P W K A F + step05_bil P W K F A)
    by (rewrite swap; ring).
  unfold step05_bil, step05_add. repeat rewrite <- sumN_plus.
  apply sumN_ext. intros p _. repeat rewrite <- sumN_plus.
  apply sumN_ext. intros q _. rewrite dot_add_l, !dot_add_r. ring.
Qed.

Theorem v0249_step05_grouped_order_parameters :
  (forall (P W D E B : nat) (K alpha beta X Xhat : Mat),
    (0 < B)%nat -> (forall p q, K p q = K q p) ->
    - (1/2) * step05_bil P W K
      (step05_add (step05_mix D alpha X) (step05_mix E beta Xhat))
      (step05_add (step05_mix D alpha X) (step05_mix E beta Xhat)) =
    - (1/2) * step05_op P W D D K alpha alpha X X
    - step05_op P W E D K beta alpha Xhat X
    - (INR B / 2) * (step05_op P W E E K beta beta Xhat Xhat / INR B)) /\
  (forall (B : nat) (F G : Vec),
    (0 < B)%nat ->
    (sumN B F / INR B) * (sumN B G / INR B) =
      sumN B (fun b => sumN B (fun c => F b * G c)) / (INR B)^2) /\
  (forall (B : nat) (sig2 gamma : R) (x feta fnext iNext rho delta Ract gOther : Vec),
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (1 + x b / 2) ^ 2 * (rho b * delta b) ^ 2)) /\
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (1 + x b / 2) * (feta b) * (rho b * delta b) * (rho b * delta b * Ract b / sig2))) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (feta b) * (1 + x b / 2) * (rho b * delta b * Ract b / sig2) * (rho b * delta b))) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (feta b) ^ 2 * (rho b * delta b * Ract b / sig2) ^ 2)) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) ^ 2) =
     sumN B (fun b => (iNext b - fnext b)^2 + 2 * (iNext b - fnext b) * gamma * rho b * feta b + gamma^2 * (rho b)^2 * (feta b)^2)) /\
    (sumN B (fun b => ((1 + x b / 2) * (rho b * delta b)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (1 + x b / 2) * (rho b * delta b) * (iNext b - fnext b) + (1 + x b / 2) * (rho b * delta b) * gamma * rho b * feta b)) /\
    (sumN B (fun b => ((feta b) * (rho b * delta b * Ract b / sig2)) * (iNext b + gamma * rho b * feta b - fnext b)) =
     sumN B (fun b => (feta b) * (rho b * delta b * Ract b / sig2) * (iNext b - fnext b) + (feta b) * (rho b * delta b * Ract b / sig2) * gamma * rho b * feta b)) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((1 + x b / 2) * (rho b * delta b))) =
     sumN B (fun b => (iNext b - fnext b) * (1 + x b / 2) * (rho b * delta b) + gamma * rho b * feta b * (1 + x b / 2) * (rho b * delta b))) /\
    (sumN B (fun b => (iNext b + gamma * rho b * feta b - fnext b) * ((feta b) * (rho b * delta b * Ract b / sig2))) =
     sumN B (fun b => (iNext b - fnext b) * (feta b) * (rho b * delta b * Ract b / sig2) + gamma * rho b * feta b * (feta b) * (rho b * delta b * Ract b / sig2))) /\
    (sumN B (fun b => 0 * gOther b) =
     sumN B (fun b => 0)) /\
    (sumN B (fun b => gOther b * 0) =
     sumN B (fun b => 0))).
Proof.
  split.
  - intros P W D E B K alpha beta X Xhat hB sym.
    rewrite step05_expand by exact sym. rewrite !step05_group.
    assert (nz : INR B <> 0) by (apply Rgt_not_eq, lt_0_INR; exact hB).
    field. exact nz.
  - split.
    + intros B F G hB.
      transitivity (sumN B F * sumN B G / (INR B)^2).
      * assert (nz : INR B <> 0) by (apply Rgt_not_eq, lt_0_INR; exact hB).
        field. exact nz.
      * rewrite <- sumN_scale_r. f_equal. apply sumN_ext.
        intros b _. rewrite sumN_scale_l. reflexivity.
    + exact (@step05_local_blocks).
Qed.
