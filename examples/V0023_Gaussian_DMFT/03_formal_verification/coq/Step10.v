From Coq Require Import Reals Lra Psatz.
Open Scope R_scope.

Record M2 := mkM2 {
  m11 : R;
  m12 : R;
  m21 : R;
  m22 : R
}.

Definition M2eq (A B : M2) : Prop :=
  m11 A = m11 B /\ m12 A = m12 B /\ m21 A = m21 B /\ m22 A = m22 B.

Definition M2add (A B : M2) : M2 :=
  mkM2 (m11 A + m11 B) (m12 A + m12 B) (m21 A + m21 B) (m22 A + m22 B).

Definition M2sub (A B : M2) : M2 :=
  mkM2 (m11 A - m11 B) (m12 A - m12 B) (m21 A - m21 B) (m22 A - m22 B).

Definition M2mul (A B : M2) : M2 :=
  mkM2 (m11 A * m11 B + m12 A * m21 B)
       (m11 A * m12 B + m12 A * m22 B)
       (m21 A * m11 B + m22 A * m21 B)
       (m21 A * m12 B + m22 A * m22 B).

Definition M2trans (A : M2) : M2 :=
  mkM2 (m11 A) (m21 A) (m12 A) (m22 A).

Definition M2scale (c : R) (A : M2) : M2 :=
  mkM2 (c * m11 A) (c * m12 A) (c * m21 A) (c * m22 A).

Definition M2id : M2 := mkM2 1 0 0 1.

Definition outer (u v : R * R) : M2 :=
  let (u1, u2) := u in
  let (v1, v2) := v in
  mkM2 (u1 * v1) (u1 * v2) (u2 * v1) (u2 * v2).

Definition Pnext1 (P A Q1 : M2) (b : R * R) (B : R) : M2 :=
  M2add (M2add (M2add P (M2mul P (M2trans A)))
               (M2add (M2mul A (M2trans P)) (M2scale (1/B) (M2sub Q1 (outer b b)))))
         (M2scale ((B-1)/B) (M2mul (M2mul A P) (M2trans A))).

Definition Pnext2 (P A Q1 : M2) (b : R * R) (B : R) : M2 :=
  M2add (M2mul (M2add M2id A) (M2mul P (M2trans (M2add M2id A))))
         (M2scale (1/B) (M2sub (M2sub Q1 (outer b b)) (M2mul (M2mul A P) (M2trans A)))).

Definition frob_inner (A B : M2) : R :=
  m11 A * m11 B + m12 A * m12 B + m21 A * m21 B + m22 A * m22 B.

Lemma eq30_Pnext_equiv :
  forall (P A Q1 : M2) (b : R * R) (B : R),
    B <> 0 ->
    m12 P = m21 P ->
    M2eq (Pnext1 P A Q1 b B) (Pnext2 P A Q1 b B).
Proof.
  intros P A Q1 b B HB HP.
  destruct b as (b1,b2).
  unfold M2eq, Pnext1, Pnext2, M2add, M2sub, M2mul, M2trans, M2scale, M2id, outer.
  simpl.
  repeat split; rewrite HP; field; assumption.
Qed.

Lemma eq30_symmetry :
  forall (P A Q1 : M2) (b : R * R) (B : R),
    B <> 0 ->
    m12 P = m21 P ->
    m12 Q1 = m21 Q1 ->
    m12 (Pnext2 P A Q1 b B) = m21 (Pnext2 P A Q1 b B).
Proof.
  intros P A Q1 b B HB HP HQ.
  destruct b as (b1,b2).
  unfold Pnext2, M2add, M2sub, M2mul, M2trans, M2scale, M2id, outer.
  simpl.
  rewrite HP. rewrite HQ.
  field; assumption.
Qed.

Lemma eq30_B1_reduction :
  forall (P A Q1 : M2) (b : R * R),
    m12 P = m21 P ->
    M2eq (Pnext2 P A Q1 b 1)
          (M2add (M2add (M2add P (M2mul P (M2trans A)))
                        (M2mul A (M2trans P)))
                 (M2sub Q1 (outer b b))).
Proof.
  intros P A Q1 b HP.
  destruct b as (b1,b2).
  unfold M2eq, Pnext2, M2add, M2sub, M2mul, M2trans, M2scale, M2id, outer.
  simpl.
  repeat split; rewrite HP; field; try lra.
Qed.

Lemma eq34_covariance :
  forall (p0 m0 m1 W0 W1 cbar : R),
    cbar = p0 * m0 + (1 - p0) * m1 ->
    p0 * (W0 + (m0 - cbar)^2) + (1 - p0) * (W1 + (m1 - cbar)^2) =
    p0 * (W0 + m0^2) + (1 - p0) * (W1 + m1^2) - cbar^2.
Proof.
  intros. subst. ring.
Qed.

Lemma eq37_markov_bridge :
  forall (a b : R),
    let M := mkM2 a (1-a) b (1-b) in
    let M2 := M2mul M M in
    m11 M2 + m12 M2 = 1 /\ m21 M2 + m22 M2 = 1.
Proof.
  intros a b.
  simpl.
  split; ring.
Qed.

Lemma eq32_gram_isometry :
  forall (u1 u2 v1 v2 w1 w2 z1 z2 : R),
    frob_inner (outer (u1,u2) (v1,v2)) (outer (w1,w2) (z1,z2)) =
    (u1*w1 + u2*w2) * (v1*z1 + v2*z2).
Proof.
  intros. unfold frob_inner, outer. simpl. ring.
Qed.

Theorem v0023_step10_closed_macro_evolution_and_symmetry :
  (forall (P A Q1 : M2) (b : R * R) (B : R),
     B <> 0 ->
     m12 P = m21 P ->
     M2eq (Pnext1 P A Q1 b B) (Pnext2 P A Q1 b B)) /\
  (forall (P A Q1 : M2) (b : R * R) (B : R),
     B <> 0 ->
     m12 P = m21 P ->
     m12 Q1 = m21 Q1 ->
     m12 (Pnext2 P A Q1 b B) = m21 (Pnext2 P A Q1 b B)) /\
  (forall (P A Q1 : M2) (b : R * R),
     m12 P = m21 P ->
     M2eq (Pnext2 P A Q1 b 1)
           (M2add (M2add (M2add P (M2mul P (M2trans A)))
                         (M2mul A (M2trans P)))
                  (M2sub Q1 (outer b b)))) /\
  (forall (p0 m0 m1 W0 W1 cbar : R),
     cbar = p0 * m0 + (1 - p0) * m1 ->
     p0 * (W0 + (m0 - cbar)^2) + (1 - p0) * (W1 + (m1 - cbar)^2) =
     p0 * (W0 + m0^2) + (1 - p0) * (W1 + m1^2) - cbar^2) /\
  (forall (a b : R),
     let M := mkM2 a (1-a) b (1-b) in
     let M2 := M2mul M M in
     m11 M2 + m12 M2 = 1 /\ m21 M2 + m22 M2 = 1) /\
  (forall (u1 u2 v1 v2 w1 w2 z1 z2 : R),
     frob_inner (outer (u1,u2) (v1,v2)) (outer (w1,w2) (z1,z2)) =
     (u1*w1 + u2*w2) * (v1*z1 + v2*z2)).
Proof.
  split.
  { intros P A Q1 b B HB HP.
    exact (eq30_Pnext_equiv P A Q1 b B HB HP). }
  split.
  { intros P A Q1 b B HB HP HQ.
    exact (eq30_symmetry P A Q1 b B HB HP HQ). }
  split.
  { intros P A Q1 b HP.
    exact (eq30_B1_reduction P A Q1 b HP). }
  split.
  { intros p0 m0 m1 W0 W1 cbar Hc.
    exact (eq34_covariance p0 m0 m1 W0 W1 cbar Hc). }
  split.
  { intros a b.
    exact (eq37_markov_bridge a b). }
  { intros u1 u2 v1 v2 w1 w2 z1 z2.
    exact (eq32_gram_isometry u1 u2 v1 v2 w1 w2 z1 z2). }
Qed.
