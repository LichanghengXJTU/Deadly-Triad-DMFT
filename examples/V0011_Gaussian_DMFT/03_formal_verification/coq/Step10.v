From Coq Require Import Reals Lra Psatz.
From V0001DMFT Require Import Step01_03_MicroFGF_Dirac_Fourier.
From V0001DMFT Require Import Step09_10_TiltedWick_ClosedEvolution Step11_ExactTwoPhase_MarkovBridge_NonlinearBatch.
Open Scope R_scope.

Record DMFTMat2 : Type := mkDMFTMat2 {
  dm11 : R;
  dm12 : R;
  dm21 : R;
  dm22 : R
}.

Definition dm_I : DMFTMat2 := mkDMFTMat2 1 0 0 1.

Definition dm_add (A B : DMFTMat2) : DMFTMat2 :=
  mkDMFTMat2 (dm11 A + dm11 B) (dm12 A + dm12 B)
             (dm21 A + dm21 B) (dm22 A + dm22 B).

Definition dm_sub (A B : DMFTMat2) : DMFTMat2 :=
  mkDMFTMat2 (dm11 A - dm11 B) (dm12 A - dm12 B)
             (dm21 A - dm21 B) (dm22 A - dm22 B).

Definition dm_scale (c : R) (A : DMFTMat2) : DMFTMat2 :=
  mkDMFTMat2 (c * dm11 A) (c * dm12 A)
             (c * dm21 A) (c * dm22 A).

Definition dm_mul (A B : DMFTMat2) : DMFTMat2 :=
  mkDMFTMat2
    (dm11 A * dm11 B + dm12 A * dm21 B)
    (dm11 A * dm12 B + dm12 A * dm22 B)
    (dm21 A * dm11 B + dm22 A * dm21 B)
    (dm21 A * dm12 B + dm22 A * dm22 B).

Definition dm_trans (A : DMFTMat2) : DMFTMat2 :=
  mkDMFTMat2 (dm11 A) (dm21 A) (dm12 A) (dm22 A).

Definition dm_trace (A : DMFTMat2) : R := dm11 A + dm22 A.

Definition dm_frob (A : DMFTMat2) : R :=
  dm11 A * dm11 A + dm12 A * dm12 A +
  dm21 A * dm21 A + dm22 A * dm22 A.

Lemma dm_ext : forall A B : DMFTMat2,
  dm11 A = dm11 B ->
  dm12 A = dm12 B ->
  dm21 A = dm21 B ->
  dm22 A = dm22 B -> A = B.
Proof.
  intros A B H11 H12 H21 H22.
  destruct A as [a b c d].
  destruct B as [a' b' c' d'].
  simpl in *.
  subst a'. subst b'. subst c'. subst d'.
  reflexivity.
Qed.

Lemma dm_trans_trans : forall A : DMFTMat2,
  dm_trans (dm_trans A) = A.
Proof.
  intros [a b c d].
  unfold dm_trans.
  simpl.
  reflexivity.
Qed.

Lemma dm_mul_assoc : forall A B C : DMFTMat2,
  dm_mul (dm_mul A B) C = dm_mul A (dm_mul B C).
Proof.
  intros A B C.
  apply dm_ext; unfold dm_mul; simpl; ring.
Qed.

Lemma dm_trans_mul : forall A B : DMFTMat2,
  dm_trans (dm_mul A B) = dm_mul (dm_trans B) (dm_trans A).
Proof.
  intros A B.
  apply dm_ext; unfold dm_trans, dm_mul; simpl; ring.
Qed.

Lemma dm_frob_trace : forall P : DMFTMat2,
  dm_frob P = dm_trace (dm_mul P (dm_trans P)).
Proof.
  intros P.
  destruct P as [a b c d].
  unfold dm_frob, dm_trace, dm_mul, dm_trans.
  simpl.
  ring.
Qed.

Lemma dm_gram_isometry : forall A V B : DMFTMat2,
  dm_frob (dm_mul (dm_mul A V) B) =
  dm_trace
    (dm_mul
       (dm_mul (dm_mul (dm_mul A V) B) (dm_trans B))
       (dm_mul (dm_trans V) (dm_trans A))).
Proof.
  intros A V B.
  rewrite dm_frob_trace.
  rewrite (dm_trans_mul (dm_mul A V) B).
  rewrite (dm_trans_mul A V).
  repeat rewrite dm_mul_assoc.
  reflexivity.
Qed.

Definition dm_Pnext1 (B : R) (P A Q bb : DMFTMat2) : DMFTMat2 :=
  dm_add
    (dm_add
       (dm_add P (dm_mul A P))
       (dm_mul P (dm_trans A)))
    (dm_add
       (dm_scale (1 / B) (dm_sub Q bb))
       (dm_scale ((B - 1) / B)
                 (dm_mul (dm_mul A P) (dm_trans A)))).

Definition dm_Pnext2 (B : R) (P A Q bb : DMFTMat2) : DMFTMat2 :=
  dm_add
    (dm_mul (dm_add dm_I A) (dm_mul P (dm_trans (dm_add dm_I A))))
    (dm_scale (1 / B)
              (dm_sub (dm_sub Q bb)
                      (dm_mul (dm_mul A P) (dm_trans A)))).

Lemma dm_batch_noise_equivalence :
  forall (B : R) (P A Q bb : DMFTMat2),
    B <> 0 ->
    dm_Pnext1 B P A Q bb = dm_Pnext2 B P A Q bb.
Proof.
  intros B P A Q bb HB.
  apply dm_ext;
    unfold dm_Pnext1, dm_Pnext2, dm_add, dm_sub, dm_scale, dm_mul, dm_trans, dm_I;
    simpl; field; exact HB.
Qed.

Theorem v0011_step10_closed_macro_evolution_and_symmetry :
  (forall (B : R) (P A Q bb : DMFTMat2),
      B <> 0 ->
      dm_Pnext1 B P A Q bb = dm_Pnext2 B P A Q bb) /\
  (forall p0 p1 m0 m1 W0 W1 cb : R,
      p0 + p1 = 1 ->
      cb = p0 * m0 + p1 * m1 ->
      m0 = 0 ->
      W0 = 0 ->
      p0 * (W0 + (m0 - cb) ^ 2) + p1 * (W1 + (m1 - cb) ^ 2) =
      p1 * W1 + p0 * p1 * m1 ^ 2) /\
  (forall Bbridge c_start c_end : R,
      Bbridge <> 0 ->
      c_start + Bbridge * ((c_end - c_start) / Bbridge) = c_end) /\
  (forall Phi Psi V : DMFTMat2,
      dm_frob (dm_mul (dm_mul (dm_trans Phi) V) Psi) =
      dm_trace
        (dm_mul
           (dm_mul (dm_mul (dm_mul (dm_trans Phi) V) Psi) (dm_trans Psi))
           (dm_mul (dm_trans V) Phi))).
Proof.
  repeat split.
  - apply dm_batch_noise_equivalence.
  - intros p0 p1 m0 m1 W0 W1 cb Hsum Hcb Hm0 HW0.
    subst m0.
    subst W0.
    subst cb.
    nra.
  - intros Bbridge c_start c_end HBridge.
    field; exact HBridge.
  - intros Phi Psi V.
    pose proof (dm_gram_isometry (dm_trans Phi) V Psi) as Hgram.
    rewrite dm_trans_trans in Hgram.
    exact Hgram.
Qed.
