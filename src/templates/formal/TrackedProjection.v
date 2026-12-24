(* The two physical rows may use distinct normalized feature columns
   and visit indices on the same batch b and trajectory q. *)
Definition trackedCharge (S B : nat) (u : nat -> R) (x g : nat -> nat -> R)
    (s : nat -> nat -> nat) (q : nat) : R :=
  sumN S (fun j => u j * (x q j +
    sumN B (fun b => if Nat.eq_dec (s q b) j then g q b else 0))).

Definition trackedOld (S : nat) (u : nat -> R) (x : nat -> nat -> R) (q : nat) : R :=
  sumN S (fun j => u j * x q j).

Definition trackedDraw (B : nat) (u : nat -> R) (g : nat -> nat -> R)
    (s : nat -> nat -> nat) (q : nat) : R :=
  sumN B (fun b => u (s q b) * g q b).

Lemma trackedVisit (S i : nat) (u : nat -> R) (h : R) (hi : (i < S)%nat) :
    sumN S (fun j => u j * (if Nat.eq_dec i j then h else 0)) = u i * h.
Proof.
  induction S as [|n IH]; [lia|].
  cbn [sumN]. destruct (Nat.eq_dec i n) as [e|e].
  - subst i.
    assert (Hz : sumN n (fun j => u j * (if Nat.eq_dec n j then h else 0)) = 0).
    { transitivity (sumN n (fun _ => 0)); [|apply sumN_zero]. apply sumN_ext. intros j hj.
      destruct (Nat.eq_dec n j); [lia|ring]. }
    rewrite Hz. ring.
  - rewrite IH by lia. ring.
Qed.

Lemma trackedProject (S B : nat) (u : nat -> R) (x g : nat -> nat -> R)
    (s : nat -> nat -> nat) (hs : forall q b, (b < B)%nat -> (s q b < S)%nat) (q : nat) :
    trackedCharge S B u x g s q = trackedOld S u x q + trackedDraw B u g s q.
Proof.
  unfold trackedCharge, trackedOld, trackedDraw.
  transitivity (sumN S (fun j => u j * x q j +
    sumN B (fun b => u j * (if Nat.eq_dec (s q b) j then g q b else 0)))).
  - apply sumN_ext. intros j _. rewrite sumN_scale_l. ring.
  - rewrite sumN_plus, sumN_comm. f_equal. apply sumN_ext.
    intros b hb. apply trackedVisit. apply hs. exact hb.
Qed.

Lemma trackedLinear (S : nat) (u : nat -> R) (x y : nat -> nat -> R) (a b : R) (q : nat) :
    trackedOld S u (fun r j => a*x r j + b*y r j) q =
      a*trackedOld S u x q + b*trackedOld S u y q.
Proof.
  unfold trackedOld. rewrite <- sumN_scale_l, <- sumN_scale_l, <- sumN_plus.
  apply sumN_ext. intros. ring.
Qed.

(* x and y are rows after the deterministic map. The marks g and f
   include their step sizes and the batch divisor. *)
Theorem trackedCovariance (S B Q : nat) (u v w : nat -> R) (x y g f : nat -> nat -> R)
    (s t : nat -> nat -> nat) (mx my mg mf : R)
    (hs : forall q b, (b < B)%nat -> (s q b < S)%nat)
    (ht : forall q b, (b < B)%nat -> (t q b < S)%nat) :
    let X := fun q => trackedOld S u x q - mx in
    let Y := fun q => trackedOld S v y q - my in
    let G := fun q => trackedDraw B u g s q - mg in
    let F := fun q => trackedDraw B v f t q - mf in
    sumN Q (fun q => w q * (trackedCharge S B u x g s q - (mx+mg)) *
                            (trackedCharge S B v y f t q - (my+mf))) =
      sumN Q (fun q => w q * X q * Y q) + sumN Q (fun q => w q * X q * F q) +
      sumN Q (fun q => w q * G q * Y q) + sumN Q (fun q => w q * G q * F q).
Proof.
  cbv zeta. rewrite <- sumN_plus, <- sumN_plus, <- sumN_plus.
  apply sumN_ext. intros q _. rewrite (trackedProject S B u x g s hs), (trackedProject S B v y f t ht). ring.
Qed.
