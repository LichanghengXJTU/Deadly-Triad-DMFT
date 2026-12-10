From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Definition sum2 (f : nat -> R) : R := f 0%nat + f 1%nat.

Definition cbar (p0 p1 m0 m1 : R) : R := p0 * m0 + p1 * m1.

Definition Conj4 (A B C D : Prop) : Prop := A /\ B /\ C /\ D.

Lemma v0037_noise_matrix_identity :
  forall (B A P Q1 bb : R),
    B <> 0 ->
    P + P * A + A * P + (1 / B) * (Q1 - bb) +
        ((B - 1) / B) * (A * P * A)
    = (1 + A) * P * (1 + A) +
        (1 / B) * (Q1 - bb - A * P * A).
Proof.
  intros B A P Q1 bb HB.
  field; repeat split; try assumption; try lra; try ring.
Qed.

Lemma v0037_total_covariance_identity :
  forall (p0 p1 m0 m1 W0 W1 : R),
    p0 + p1 = 1 ->
    p0 * (W0 + (m0 - cbar p0 p1 m0 m1) * (m0 - cbar p0 p1 m0 m1)) +
    p1 * (W1 + (m1 - cbar p0 p1 m0 m1) * (m1 - cbar p0 p1 m0 m1))
    = p0 * (W0 + m0 * m0) + p1 * (W1 + m1 * m1) -
      (cbar p0 p1 m0 m1) * (cbar p0 p1 m0 m1).
Proof.
  intros p0 p1 m0 m1 W0 W1 Hp.
  assert (Hp1 : p1 = 1 - p0) by lra.
  rewrite Hp1.
  unfold cbar.
  ring.
Qed.

Lemma v0037_markov_bridge_identity :
  forall (pr : nat -> R) (T : nat -> nat -> R) (f : nat -> R),
    sum2 (fun s => pr s * sum2 (fun t => T s t * f t))
    = sum2 (fun t => (sum2 (fun s => pr s * T s t)) * f t).
Proof.
  intros pr T f.
  unfold sum2.
  simpl.
  ring.
Qed.

Lemma v0037_frobenius_gram_diag_identity :
  forall (Phi V Psi : nat -> R),
    sum2 (fun i => (Phi i * V i * Psi i) * (Phi i * V i * Psi i))
    = sum2 (fun i => (Phi i * Phi i) * V i * (Psi i * Psi i) * V i).
Proof.
  intros Phi V Psi.
  unfold sum2.
  simpl.
  ring.
Qed.

Theorem v0037_step10_closed_macro_evolution_and_symmetry :
  forall (B A P Q1 bb p0 p1 m0 m1 W0 W1 : R)
         (pr : nat -> R) (T : nat -> nat -> R) (f : nat -> R)
         (Phi V Psi : nat -> R),
    B <> 0 ->
    p0 + p1 = 1 ->
    Conj4
      (P + P * A + A * P + (1 / B) * (Q1 - bb) +
          ((B - 1) / B) * (A * P * A)
        = (1 + A) * P * (1 + A) +
          (1 / B) * (Q1 - bb - A * P * A))
      (p0 * (W0 + (m0 - cbar p0 p1 m0 m1) * (m0 - cbar p0 p1 m0 m1)) +
          p1 * (W1 + (m1 - cbar p0 p1 m0 m1) * (m1 - cbar p0 p1 m0 m1))
        = p0 * (W0 + m0 * m0) + p1 * (W1 + m1 * m1) -
          (cbar p0 p1 m0 m1) * (cbar p0 p1 m0 m1))
      (sum2 (fun s => pr s * sum2 (fun t => T s t * f t))
        = sum2 (fun t => (sum2 (fun s => pr s * T s t)) * f t))
      (sum2 (fun i => (Phi i * V i * Psi i) * (Phi i * V i * Psi i))
        = sum2 (fun i => (Phi i * Phi i) * V i * (Psi i * Psi i) * V i)).
Proof.
  intros B A P Q1 bb p0 p1 m0 m1 W0 W1 pr T f Phi V Psi HB Hp.
  unfold Conj4.
  repeat split.
  - apply (v0037_noise_matrix_identity B A P Q1 bb HB).
  - apply (v0037_total_covariance_identity p0 p1 m0 m1 W0 W1 Hp).
  - apply (v0037_markov_bridge_identity pr T f).
  - apply (v0037_frobenius_gram_diag_identity Phi V Psi).
Qed.
